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
import ComposeLife.ExternalDeps.Model

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open Jvm

/-- Private extension domain for self-contained Compose `Rect` JVM verification. -/
inductive RectExt where
  | empty
  deriving DecidableEq, Repr, Inhabited

abbrev RectVal := Jvm.JvmVal RectExt
abbrev RectState := Jvm.JvmState RectExt Unit

def rectInitState (slots : List (Nat × RectVal))
    (jvmHeap : Jvm.JvmHeap RectExt := {}) : RectState :=
  Jvm.initJvmState slots (.i32 0) () jvmHeap

def rectObj (l t r b : Float32) : Jvm.HeapObj RectExt :=
  .instance "androidx/compose/ui/geometry/Rect"
    [("left", .f32 l), ("top", .f32 t), ("right", .f32 r), ("bottom", .f32 b)]

def rectHeap (l t r b : Float32) : Jvm.JvmHeap RectExt :=
  { objects := #[rectObj l t r b] }

def rectTwoHeap (l1 t1 r1 b1 l2 t2 r2 b2 : Float32) : Jvm.JvmHeap RectExt :=
  { objects := #[rectObj l1 t1 r1 b1, rectObj l2 t2 r2 b2] }

def rectAndObjHeap (l t r b : Float32) : Jvm.JvmHeap RectExt :=
  { objects := #[rectObj l t r b, .instance "java/lang/Object" []] }

def rectZeroStaticHeap (l t r b : Float32) : Jvm.JvmHeap RectExt :=
  (rectHeap l t r b).setStatic "androidx/compose/ui/geometry/Rect" "Zero" (.heapRef 0)

/-! ### Pure specification models for `androidx.compose.ui.geometry.Rect` -/

/-- IEEE-754 binary32 `+Infinity` (`0x7F800000`). -/
def rectPosInf : Float32 := Float32.ofBits 2139095040

/-- IEEE-754 binary32 `2.0f` (`0x40000000`). -/
def rectTwo : Float32 := Float32.ofBits 1073741824

/-- Exact model of `java.lang.Float.floatToIntBits` (collapses all NaNs to `0x7fc00000`). -/
def rectFloatToIntBits (f : Float32) : UInt32 :=
  if f.isNaN then (0x7fc00000 : UInt32) else f.toBits

/-- Exact model of `java.lang.Float.compare(float, float)`. -/
def rectFloatCompare (a b : Float32) : UInt32 :=
  if a < b then (4294967295 : UInt32)
  else if a > b then 1
  else
    let ba := rectFloatToIntBits a
    let bb := rectFloatToIntBits b
    if ba == bb then 0
    else if ba.toBitVec.slt bb.toBitVec then (4294967295 : UInt32)
    else 1

/-- Exact model of `java.lang.Math.min(float, float)`. -/
def rectJavaMathMinF32 (a b : Float32) : Float32 :=
  if a.isNaN then a
  else if a == 0.0 && b == 0.0 && b.toBits == 0x80000000 then b
  else if a ≤ b then a else b

/-- Exact model of `java.lang.Math.max(float, float)`. -/
def rectJavaMathMaxF32 (a b : Float32) : Float32 :=
  if a.isNaN then a
  else if a == 0.0 && b == 0.0 && a.toBits == 0x80000000 then b
  else if a ≥ b then a else b

/-- Exact model of `java.lang.Math.abs(float)`. -/
def rectJavaMathAbsF32 (a : Float32) : Float32 :=
  Float32.ofBits (a.toBits &&& 0x7FFFFFFF)

/-- Fast finiteness predicate `(floatToRawIntBits(f) & 0x7FFFFFFF) < 0x7F800000`. -/
def rectFastIsFinite (f : Float32) : Bool :=
  (f.toBits &&& 2147483647) < 2139095040

def rectIsInfinite (l t r b : Float32) : Bool :=
  (l == rectPosInf) || (t == rectPosInf) || (r == rectPosInf) || (b == rectPosInf)

def rectIsFinite (l t r b : Float32) : Bool :=
  rectFastIsFinite l && rectFastIsFinite t && rectFastIsFinite r && rectFastIsFinite b

def rectIsEmpty (l t r b : Float32) : Bool :=
  decide (r ≤ l) || decide (b ≤ t)

def rectOverlaps (l1 t1 r1 b1 l2 t2 r2 b2 : Float32) : Bool :=
  decide (l1 < r2) && decide (l2 < r1) && decide (t1 < b2) && decide (t2 < b1)

def rectContains (l t r b : Float32) (offset : UInt64) : Bool :=
  let x := ComposeLife.ExternalDeps.Model.unpackHighF32 offset
  let y := ComposeLife.ExternalDeps.Model.unpackLowF32 offset
  decide (l ≤ x) && decide (x < r) && decide (t ≤ y) && decide (y < b)

def rectHashCode (l t r b : Float32) : UInt32 :=
  (((rectFloatToIntBits l * 31 + rectFloatToIntBits t) * 31 + rectFloatToIntBits r) * 31 +
    rectFloatToIntBits b)

def rectEqualsFields (l1 t1 r1 b1 l2 t2 r2 b2 : Float32) : Bool :=
  (rectFloatCompare l1 l2 == 0) && (rectFloatCompare t1 t2 == 0) &&
    (rectFloatCompare r1 r2 == 0) && (rectFloatCompare b1 b2 == 0)

def rectToString (toStringAsFixed : Float32 → UInt32 → String) (l t r b : Float32) : String :=
  "Rect.fromLTRB(" ++ toStringAsFixed l 1 ++ ", " ++ toStringAsFixed t 1 ++ ", " ++
    toStringAsFixed r 1 ++ ", " ++ toStringAsFixed b 1 ++ ")"

/-- Read `(left, top, right, bottom)` from a heap-allocated `androidx/compose/ui/geometry/Rect`. -/
def rectReadFields? (jh : Jvm.JvmHeap RectExt) (v : RectVal) :
    Option (Float32 × Float32 × Float32 × Float32) :=
  match v with
  | .heapRef addr =>
    match jh.objects.toList[addr]? with
    | some (.instance "androidx/compose/ui/geometry/Rect" fields) =>
      match (fields.find? (fun (f, _) => f == "left")).map Prod.snd,
          (fields.find? (fun (f, _) => f == "top")).map Prod.snd,
          (fields.find? (fun (f, _) => f == "right")).map Prod.snd,
          (fields.find? (fun (f, _) => f == "bottom")).map Prod.snd with
      | some (.f32 l), some (.f32 t), some (.f32 r), some (.f32 b) => some (l, t, r, b)
      | _, _, _, _ => none
    | _ => none
  | _ => none

/-! ### Self-contained JVM hooks for `androidx.compose.ui.geometry.Rect` -/

def mkRectHooks (toStringAsFixed : Float32 → UInt32 → String := fun f _ => toString f) :
    Jvm.JvmHooks RectExt Unit where
  stepNewClass st cls :=
    match cls with
    | "androidx/compose/ui/geometry/Rect" =>
      let (addr, h') := st.jvmHeap.allocFast
        (rectObj (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0))
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/geometry/Rect$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance "androidx/compose/ui/geometry/Rect$Companion" [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ => .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", obj :: rest =>
      if obj.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/ui/geometry/Rect", "<init>", "(FFFF)V",
        b :: r :: t :: l :: .heapRef addr :: rest =>
      match l.asF32?, t.asF32?, r.asF32?, b.asF32? with
      | some vl, some vt, some vr, some vb =>
        let h' := st.jvmHeap.set addr (rectObj vl vt vr vb)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _, _, _ => .inr none
    | "androidx/compose/ui/geometry/Rect$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Rect", "getLeft", "()F", obj :: rest =>
      match rectReadFields? st.jvmHeap obj with
      | some (l, _, _, _) => .inl (some { st with pc := st.pc + 1, stack := .f32 l :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Rect", "getTop", "()F", obj :: rest =>
      match rectReadFields? st.jvmHeap obj with
      | some (_, t, _, _) => .inl (some { st with pc := st.pc + 1, stack := .f32 t :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Rect", "getRight", "()F", obj :: rest =>
      match rectReadFields? st.jvmHeap obj with
      | some (_, _, r, _) => .inl (some { st with pc := st.pc + 1, stack := .f32 r :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Rect", "getBottom", "()F", obj :: rest =>
      match rectReadFields? st.jvmHeap obj with
      | some (_, _, _, b) => .inl (some { st with pc := st.pc + 1, stack := .f32 b :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Rect", "inflate", "(F)Landroidx/compose/ui/geometry/Rect;",
        delta :: obj :: rest =>
      match rectReadFields? st.jvmHeap obj, delta.asF32? with
      | some (l, t, r, b), some d =>
        let (addr, h') := st.jvmHeap.allocFast (rectObj (l - d) (t - d) (r + d) (b + d))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Rect", "copy", "(FFFF)Landroidx/compose/ui/geometry/Rect;",
        b :: r :: t :: l :: obj :: rest =>
      match rectReadFields? st.jvmHeap obj, l.asF32?, t.asF32?, r.asF32?, b.asF32? with
      | some _, some vl, some vt, some vr, some vb =>
        let (addr, h') := st.jvmHeap.allocFast (rectObj vl vt vr vb)
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _, _, _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Size", "constructor-impl", "(J)J", .i64 p :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
    | "androidx/compose/ui/geometry/Offset", "constructor-impl", "(J)J", .i64 p :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
    | "java/lang/Math", "min", "(FF)F", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (rectJavaMathMinF32 va vb) :: rest })
      | _, _ => .inr none
    | "java/lang/Math", "max", "(FF)F", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (rectJavaMathMaxF32 va vb) :: rest })
      | _, _ => .inr none
    | "java/lang/Math", "abs", "(F)F", a :: rest =>
      match a.asF32? with
      | some va =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (rectJavaMathAbsF32 va) :: rest })
      | none => .inr none
    | "java/lang/Float", "hashCode", "(F)I", a :: rest =>
      match a.asF32? with
      | some va =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (rectFloatToIntBits va) :: rest })
      | none => .inr none
    | "java/lang/Float", "compare", "(FF)I", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (rectFloatCompare va vb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/GeometryUtilsKt", "toStringAsFixed", "(FI)Ljava/lang/String;",
        digits :: a :: rest =>
      match a.asF32?, digits.asI32? with
      | some va, some vd =>
        .inl (some { st with pc := st.pc + 1, stack := .str (toStringAsFixed va vd) :: rest })
      | _, _ => .inr none
    | _, _, _, _ => .inr none

abbrev rectHooks : Jvm.JvmHooks RectExt Unit := mkRectHooks

local instance (toStringAsFixed : Float32 → UInt32 → String) :
    Jvm.HasDefaultIsZero (mkRectHooks toStringAsFixed) := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero rectHooks := ⟨rfl⟩

private theorem rect_runRes_ifge_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List RectVal} {locs : Nat → RectVal} {jh : Jvm.JvmHeap RectExt}
    (h : (0#32).sle x.toBitVec = true) :
    Jvm.runJvmResFast rectHooks (f1 + 1) prog pc (.ifge target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast rectHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons rectHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem rect_runRes_ifge_fallthrough {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List RectVal} {locs : Nat → RectVal} {jh : Jvm.JvmHeap RectExt}
    (h : (0#32).sle x.toBitVec = false) :
    Jvm.runJvmResFast rectHooks (f1 + 1) prog pc (.ifge target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast rectHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons rectHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem rect_runRes_if_icmpge_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List RectVal} {locs : Nat → RectVal} {jh : Jvm.JvmHeap RectExt}
    (h : b.toBitVec.sle a.toBitVec = true) :
    Jvm.runJvmResFast rectHooks (f1 + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast rectHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons rectHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem rect_runRes_if_icmpge_fallthrough {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List RectVal} {locs : Nat → RectVal} {jh : Jvm.JvmHeap RectExt}
    (h : b.toBitVec.sle a.toBitVec = false) :
    Jvm.runJvmResFast rectHooks (f1 + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast rectHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons rectHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

/-! ### Bit-level & IEEE-754 comparison helper lemmas -/

private theorem rect_sext_u32_shl32 (a : UInt32) :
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

private theorem rect_sext_u32_and_low32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 4294967295 =
      a.toUInt64 &&& 0xFFFFFFFF := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 :
      (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 4294967295).toBitVec =
        BitVec.signExtend 64 a.toBitVec &&& (4294967295#64) := rfl
  have h2 :
      (a.toUInt64 &&& 0xFFFFFFFF).toBitVec =
        BitVec.setWidth 64 a.toBitVec &&& (4294967295#64) := rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth, hlt]
  · have hmask : (4294967295#64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 32 - 1) i = false
      rw [Nat.testBit_two_pow_sub_one]
      simp [hlt]
    simp only [BitVec.getElem_and, hmask, Bool.and_false]

private theorem rect_packFloatPair_eq (x y : Float32) :
    (UInt64.ofBitVec (BitVec.signExtend 64 x.toBits.toBitVec) <<<
        ((32 : UInt32) &&& 63).toUInt64) |||
      (UInt64.ofBitVec (BitVec.signExtend 64 y.toBits.toBitVec) &&& 4294967295) =
      ComposeLife.ExternalDeps.Model.packFloatPair x y := by
  rw [rect_sext_u32_shl32, rect_sext_u32_and_low32]
  rfl

private theorem rect_lshr32_toUInt32 (p : UInt64) :
    (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 =
      ComposeLife.ExternalDeps.Model.unpackHighI32 p := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((p.toBitVec.sshiftRight 32).setWidth 32).getLsbD i =
    ((p.toBitVec >>> 32).setWidth 32).getLsbD i
  have hle : ¬(64 ≤ i) := by omega
  have hadd : 32 + i < 64 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight,
    hi, hle, hadd, decide_true, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]

private theorem rect_and_low32_toUInt32 (p : UInt64) :
    (p &&& 4294967295).toUInt32 = ComposeLife.ExternalDeps.Model.unpackLowI32 p := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((p.toBitVec &&& 4294967295#64).setWidth 32).getLsbD i =
    (p.toBitVec.setWidth 32).getLsbD i
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  have hmask : (4294967295#64).getLsbD i = true := by
    rw [BitVec.getLsbD_ofNat, show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl,
      Nat.testBit_two_pow_sub_one]
    have hi64 : i < 64 := by omega
    simp [hi, hi64]
  simp only [hi, hmask, decide_true, Bool.true_and, Bool.and_true]

private theorem rect_f32_le_eq_lt_or_beq (a b : Float32) :
    decide (a ≤ b) = (decide (a < b) || (a == b)) := by
  have h1 : decide (a ≤ b) = a.toModel.le b.toModel := by
    cases hb : a.toModel.le b.toModel with
    | true => exact decide_eq_true (show a.le b = true from decide_eq_true hb)
    | false =>
      apply decide_eq_false
      intro h
      have h' : decide (a.toModel.le b.toModel = true) = true := h
      rw [hb] at h'
      contradiction
  have h2 : decide (a < b) = a.toModel.lt b.toModel := by
    cases hb : a.toModel.lt b.toModel with
    | true => exact decide_eq_true (show a.lt b = true from decide_eq_true hb)
    | false =>
      apply decide_eq_false
      intro h
      have h' : decide (a.toModel.lt b.toModel = true) = true := h
      rw [hb] at h'
      contradiction
  rw [h1, h2]
  change (Option.any (·.isLE) (a.toModel.unpack.compare b.toModel.unpack)) =
    ((a.toModel.unpack.compare b.toModel.unpack == some .lt) ||
      (a.toModel.unpack.compare b.toModel.unpack == some .eq))
  cases a.toModel.unpack.compare b.toModel.unpack with
  | none => rfl
  | some o => cases o <;> rfl

private theorem rect_f32_fcmpg_eq0 (a b : Float32) :
    ((if a < b then (4294967295 : UInt32) else if a == b then 0 else 1) == 0) = (a == b) := by
  have hlt : decide (a < b) = (a.toModel.unpack.compare b.toModel.unpack == some .lt) := by
    cases hb : a.toModel.lt b.toModel with
    | true =>
      have : decide (a < b) = true := decide_eq_true (show a.lt b = true from decide_eq_true hb)
      rw [this]; exact hb.symm
    | false =>
      have : decide (a < b) = false := by
        apply decide_eq_false; intro h
        have h' : decide (a.toModel.lt b.toModel = true) = true := h
        rw [hb] at h'; contradiction
      rw [this]; exact hb.symm
  have heq : (a == b) = (a.toModel.unpack.compare b.toModel.unpack == some .eq) := rfl
  by_cases h1 : a < b
  · have hc : (a.toModel.unpack.compare b.toModel.unpack == some .lt) = true := by
      rw [← hlt, decide_eq_true h1]
    have hneq : (a == b) = false := by
      rw [heq]
      cases hcmp : a.toModel.unpack.compare b.toModel.unpack with
      | none => rw [hcmp] at hc; contradiction
      | some o => cases o <;> simp_all
    simp [h1, hneq]
  · by_cases h2 : (a == b) = true <;> simp [h1, h2]

private theorem rect_f32_fcmpg_sge0 (a b : Float32) :
    (0#32).sle (if a < b then (4294967295 : UInt32) else if a == b then 0 else 1).toBitVec =
      !decide (a < b) := by
  by_cases hlt : a < b <;> by_cases heq : (a == b) = true <;> simp [hlt, heq]

private theorem rect_f32_beq_symm (a b : Float32) : (a == b) = (b == a) := by
  change (a.toModel.unpack.compare b.toModel.unpack == some .eq) =
    (b.toModel.unpack.compare a.toModel.unpack == some .eq)
  have hcmpInt : ∀ (x y : Int), (compare x y == .eq) = (compare y x == .eq) := by
    intro x y
    change (compareOfLessAndEq x y == .eq) = (compareOfLessAndEq y x == .eq)
    unfold compareOfLessAndEq
    by_cases h1 : x < y
    · have h2 : ¬(y < x) := by omega
      have h3 : ¬(y = x) := by omega
      simp only [h1, h2, h3, ↓reduceIte]; rfl
    · by_cases h2 : y < x
      · have h3 : ¬(x = y) := by omega
        simp only [h1, h2, h3, ↓reduceIte]; rfl
      · have h3 : x = y := by omega
        subst h3; rfl
  have hcmpNat : ∀ (x y : Nat), (compare x y == .eq) = (compare y x == .eq) := by
    intro x y
    change (compareOfLessAndEq x y == .eq) = (compareOfLessAndEq y x == .eq)
    unfold compareOfLessAndEq
    by_cases h1 : x < y
    · have h2 : ¬(y < x) := by omega
      have h3 : ¬(y = x) := by omega
      simp only [h1, h2, h3, ↓reduceIte]; rfl
    · by_cases h2 : y < x
      · have h3 : ¬(x = y) := by omega
        simp only [h1, h2, h3, ↓reduceIte]; rfl
      · have h3 : x = y := by omega
        subst h3; rfl
  have hsomeEq : ∀ (o1 o2 : Ordering), (some o1 == some o2) = (o1 == o2) := fun _ _ => rfl
  have hthenEq : ∀ (o1 o2 : Ordering), (o1.then o2 == .eq) = ((o1 == .eq) && (o2 == .eq)) := by
    intro o1 o2; cases o1 <;> cases o2 <;> rfl
  have hswapEq : ∀ (o : Ordering), (o.swap == .eq) = (o == .eq) := by
    intro o; cases o <;> rfl
  cases a.toModel.unpack with
  | notANumber => cases b.toModel.unpack <;> rfl
  | infinity s1 =>
    cases b.toModel.unpack with
    | infinity s2 => cases s1 <;> cases s2 <;> rfl
    | notANumber => rfl
    | zero s2 => cases s1 <;> cases s2 <;> rfl
    | finite s2 _ _ _ => cases s1 <;> cases s2 <;> rfl
  | zero s1 =>
    cases b.toModel.unpack with
    | notANumber => rfl
    | infinity s2 => cases s1 <;> cases s2 <;> rfl
    | zero s2 => cases s1 <;> cases s2 <;> rfl
    | finite s2 _ _ _ => cases s1 <;> cases s2 <;> rfl
  | finite s1 m1 e1 _ =>
    cases b.toModel.unpack with
    | notANumber => rfl
    | infinity s2 => cases s1 <;> cases s2 <;> rfl
    | zero s2 => cases s1 <;> cases s2 <;> rfl
    | finite s2 m2 e2 _ =>
      cases s1 <;> cases s2
      · simp only [Float.Model.UnpackedFloat.compare, hsomeEq, hswapEq, hthenEq,
          hcmpInt e1 e2, hcmpNat m1 m2]
      · rfl
      · rfl
      · simp only [Float.Model.UnpackedFloat.compare, hsomeEq, hthenEq,
          hcmpInt e1 e2, hcmpNat m1 m2]

private theorem rect_f32_fcmpl_slt0 (a b : Float32) :
    (if b < a then (1 : UInt32) else if a == b then 0 else 4294967295).toBitVec.slt 0#32 =
      !decide (b ≤ a) := by
  rw [rect_f32_le_eq_lt_or_beq b a, rect_f32_beq_symm b a]
  by_cases hlt : b < a <;> by_cases heq : (a == b) = true <;> simp [hlt, heq]

private theorem rect_u32_mask_lt_iff_sle (bits : UInt32) :
    (2139095040 : UInt32).toBitVec.sle (bits &&& 2147483647).toBitVec =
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
  have h2139 : (2139095040 : UInt32).toBitVec.toInt = (2139095040 : Int) := by decide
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

/-! ## `androidx.compose.ui.geometry.Rect` (all 51 lifted methods) -/

/-! ### Constructor, field getters, componentN, and annotations (18 methods) -/

theorem rect_init_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 25 Rect_init_prog
        (rectInitState [(0, .heapRef 0), (1, .f32 l), (2, .f32 t), (3, .f32 r), (4, .f32 b)]
          (rectHeap (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0))) =
        some (.unit, endSt) ∧
      rectReadFields? endSt.jvmHeap (.heapRef 0) = some (l, t, r, b) := by
  jvm_prove

theorem rect_getLeft_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 10 Rect_getLeft_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.f32 l, endSt) := by
  jvm_prove

theorem rect_getLeft_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 5 Rect_getLeft_annotations_prog (rectInitState []) =
        some (.unit, endSt) := by
  jvm_prove

theorem rect_getTop_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 10 Rect_getTop_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.f32 t, endSt) := by
  jvm_prove

theorem rect_getTop_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 5 Rect_getTop_annotations_prog (rectInitState []) =
        some (.unit, endSt) := by
  jvm_prove

theorem rect_getRight_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 10 Rect_getRight_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.f32 r, endSt) := by
  jvm_prove

theorem rect_getRight_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 5 Rect_getRight_annotations_prog (rectInitState []) =
        some (.unit, endSt) := by
  jvm_prove

theorem rect_getBottom_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 10 Rect_getBottom_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.f32 b, endSt) := by
  jvm_prove

theorem rect_getBottom_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 5 Rect_getBottom_annotations_prog (rectInitState []) =
        some (.unit, endSt) := by
  jvm_prove

theorem rect_component1_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 10 Rect_component1_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.f32 l, endSt) := by
  jvm_prove

theorem rect_component2_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 10 Rect_component2_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.f32 t, endSt) := by
  jvm_prove

theorem rect_component3_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 10 Rect_component3_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.f32 r, endSt) := by
  jvm_prove

theorem rect_component4_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 10 Rect_component4_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.f32 b, endSt) := by
  jvm_prove

theorem rect_getWidth_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 15 Rect_getWidth_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.f32 (r - l), endSt) := by
  jvm_prove

theorem rect_getWidth_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 5 Rect_getWidth_annotations_prog (rectInitState []) =
        some (.unit, endSt) := by
  jvm_prove

theorem rect_getHeight_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 15 Rect_getHeight_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.f32 (b - t), endSt) := by
  jvm_prove

theorem rect_getHeight_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 5 Rect_getHeight_annotations_prog (rectInitState []) =
        some (.unit, endSt) := by
  jvm_prove

theorem rect_getSize_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 55 Rect_getSize_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packFloatPair (r - l) (b - t)), endSt) := by
  rw [← rect_packFloatPair_eq]
  jvm_prove

theorem rect_getSize_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 5 Rect_getSize_NH_jbRc_annotations_prog (rectInitState []) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### Predicates: `isInfinite`, `isFinite`, `isEmpty`, `overlaps`, `contains` (8 methods) -/

private theorem rect_or2_u32 (b1 b2 : Bool) :
    (if b1 then (1 : UInt32) else 0) ||| (if b2 then 1 else 0) =
      if b1 || b2 then 1 else 0 := by
  cases b1 <;> cases b2 <;> rfl

private theorem rect_or4_u32 (b1 b2 b3 b4 : Bool) :
    (((if b1 then (1 : UInt32) else 0) ||| (if b2 then 1 else 0)) |||
      (if b3 then 1 else 0)) ||| (if b4 then 1 else 0) =
      if b1 || b2 || b3 || b4 then 1 else 0 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

private theorem rect_and4_u32 (b1 b2 b3 b4 : Bool) :
    (((if b1 then (1 : UInt32) else 0) &&& (if b2 then 1 else 0)) &&&
      (if b3 then 1 else 0)) &&& (if b4 then 1 else 0) =
      if b1 && b2 && b3 && b4 then 1 else 0 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

private theorem rect_exists_of_fast_fst {fuel : Nat} {prog : List JvmInstr} {st : RectState}
    {v : RectVal} (hpc : st.pc = 0)
    (h : (Jvm.runJvmResFast rectHooks fuel prog 0 prog st).map Prod.fst = some v) :
    ∃ endSt, Jvm.runJvmRes rectHooks fuel prog st = some (v, endSt) := by
  cases hr : Jvm.runJvmResFast rectHooks fuel prog 0 prog st with
  | none => rw [hr] at h; cases h
  | some p =>
    rw [hr] at h; cases h
    exact ⟨p.2, Jvm.runJvmRes_of_runJvmResFast0 rectHooks fuel prog st p hpc hr⟩

theorem rect_isInfinite_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 50 Rect_isInfinite_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.i32 (if rectIsInfinite l t r b then 1 else 0), endSt) := by
  apply rect_exists_of_fast_fst rfl
  let locs0 : Nat → RectVal := Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 0)
  let h0 := rectHeap l t r b
  let u2 : UInt32 := if (t == rectPosInf) then 1 else 0
  let u3 : UInt32 := if (r == rectPosInf) then 1 else 0
  let u4 : UInt32 := if (b == rectPosInf) then 1 else 0
  have h35 : ∀ (f : Nat) (acc : UInt32),
      (Jvm.runJvmResFast rectHooks (f + 1) Rect_isInfinite_prog 35 (Rect_isInfinite_prog.drop 35)
        ⟨35, [.i32 acc], locs0, h0, ()⟩).map Prod.fst = some (.i32 acc) := by
    intro f acc; dsimp only [Rect_isInfinite_prog, List.drop]; jvm_auto_step
  have h26 : ∀ (f : Nat) (acc : UInt32),
      (Jvm.runJvmResFast rectHooks (f + 9) Rect_isInfinite_prog 26 (Rect_isInfinite_prog.drop 26)
        ⟨26, [.i32 acc], locs0, h0, ()⟩).map Prod.fst = some (.i32 (acc ||| u4)) := by
    intro f acc
    dsimp only [Rect_isInfinite_prog, List.drop, h0, rectHeap, rectObj, locs0]
    jvm_auto_step; dsimp only
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((b == rectPosInf)))) (fun hc => ?_) (fun hc => ?_)
    · have hcmp : ((if b < Float32.ofBits 2139095040 then (4294967295 : UInt32)
          else if b == Float32.ofBits 2139095040 then 0 else 1) == 0) = false := by
        rw [rect_f32_fcmpg_eq0]; exact hc
      rw [Jvm.runJvmResFast_ifne_branch (hooks := rectHooks) (h := hcmp)]
      dsimp only [Rect_isInfinite_prog, List.drop]
      jvm_auto_step
      exact congrArg (fun x => some (JvmVal.i32 (acc ||| x))) (by dsimp only [u4]; simp [hc])
    · have hcmp : (if b < Float32.ofBits 2139095040 then (4294967295 : UInt32)
          else if b == Float32.ofBits 2139095040 then 0 else 1) = 0 :=
        beq_iff_eq.mp (by rw [rect_f32_fcmpg_eq0]; exact hc)
      rw [Jvm.runJvmResFast_ifne_fallthrough (hooks := rectHooks) (h := hcmp)]
      jvm_auto_step
      exact congrArg (fun x => some (JvmVal.i32 (acc ||| x))) (by dsimp only [u4]; simp [hc])
  have h17 : ∀ (f : Nat) (acc : UInt32),
      (Jvm.runJvmResFast rectHooks (f + 18) Rect_isInfinite_prog 17 (Rect_isInfinite_prog.drop 17)
        ⟨17, [.i32 acc], locs0, h0, ()⟩).map Prod.fst = some (.i32 ((acc ||| u3) ||| u4)) := by
    intro f acc
    dsimp only [Rect_isInfinite_prog, List.drop, h0, rectHeap, rectObj, locs0]
    jvm_auto_step; dsimp only
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((r == rectPosInf)))) (fun hc => ?_) (fun hc => ?_)
    · have hcmp : ((if r < Float32.ofBits 2139095040 then (4294967295 : UInt32)
          else if r == Float32.ofBits 2139095040 then 0 else 1) == 0) = false := by
        rw [rect_f32_fcmpg_eq0]; exact hc
      rw [Jvm.runJvmResFast_ifne_branch (hooks := rectHooks) (h := hcmp)]
      dsimp only [Rect_isInfinite_prog, List.drop]
      jvm_step_n 2; dsimp only
      have htail := h26 (f + 2) (acc ||| 0)
      dsimp only [Rect_isInfinite_prog, List.drop, h0, rectHeap, rectObj, locs0] at htail ⊢
      rw [htail]; dsimp only [u3]; simp [hc]
    · have hcmp : (if r < Float32.ofBits 2139095040 then (4294967295 : UInt32)
          else if r == Float32.ofBits 2139095040 then 0 else 1) = 0 :=
        beq_iff_eq.mp (by rw [rect_f32_fcmpg_eq0]; exact hc)
      rw [Jvm.runJvmResFast_ifne_fallthrough (hooks := rectHooks) (h := hcmp)]
      jvm_step_n 3; dsimp only
      have htail := h26 (f + 1) (acc ||| 1)
      dsimp only [Rect_isInfinite_prog, List.drop, h0, rectHeap, rectObj, locs0] at htail ⊢
      rw [htail]; dsimp only [u3]; simp [hc]
  have h8 : ∀ (f : Nat) (acc : UInt32),
      (Jvm.runJvmResFast rectHooks (f + 27) Rect_isInfinite_prog 8 (Rect_isInfinite_prog.drop 8)
        ⟨8, [.i32 acc], locs0, h0, ()⟩).map Prod.fst =
      some (.i32 (((acc ||| u2) ||| u3) ||| u4)) := by
    intro f acc
    dsimp only [Rect_isInfinite_prog, List.drop, h0, rectHeap, rectObj, locs0]
    jvm_auto_step; dsimp only
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((t == rectPosInf)))) (fun hc => ?_) (fun hc => ?_)
    · have hcmp : ((if t < Float32.ofBits 2139095040 then (4294967295 : UInt32)
          else if t == Float32.ofBits 2139095040 then 0 else 1) == 0) = false := by
        rw [rect_f32_fcmpg_eq0]; exact hc
      rw [Jvm.runJvmResFast_ifne_branch (hooks := rectHooks) (h := hcmp)]
      dsimp only [Rect_isInfinite_prog, List.drop]
      jvm_step_n 2; dsimp only
      have htail := h17 (f + 2) (acc ||| 0)
      dsimp only [Rect_isInfinite_prog, List.drop, h0, rectHeap, rectObj, locs0] at htail ⊢
      rw [htail]; dsimp only [u2]; simp [hc]
    · have hcmp : (if t < Float32.ofBits 2139095040 then (4294967295 : UInt32)
          else if t == Float32.ofBits 2139095040 then 0 else 1) = 0 :=
        beq_iff_eq.mp (by rw [rect_f32_fcmpg_eq0]; exact hc)
      rw [Jvm.runJvmResFast_ifne_fallthrough (hooks := rectHooks) (h := hcmp)]
      jvm_step_n 3; dsimp only
      have htail := h17 (f + 1) (acc ||| 1)
      dsimp only [Rect_isInfinite_prog, List.drop, h0, rectHeap, rectObj, locs0] at htail ⊢
      rw [htail]; dsimp only [u2]; simp [hc]
  dsimp only [rectInitState, Jvm.initJvmState, List.foldl, rectHeap, rectObj]
  jvm_auto_step; dsimp only
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((l == rectPosInf)))) (fun hc => ?_) (fun hc => ?_)
  · have hcmp : ((if l < Float32.ofBits 2139095040 then (4294967295 : UInt32)
        else if l == Float32.ofBits 2139095040 then 0 else 1) == 0) = false := by
      rw [rect_f32_fcmpg_eq0]; exact hc
    rw [Jvm.runJvmResFast_ifne_branch (hooks := rectHooks) (h := hcmp)]
    dsimp only [Rect_isInfinite_prog, List.drop]
    jvm_step_n 1; dsimp only
    have htail := h8 17 0
    dsimp only [Rect_isInfinite_prog, List.drop, h0, rectHeap, rectObj, locs0] at htail ⊢
    rw [htail]
    unfold rectIsInfinite; dsimp only [u2, u3, u4]
    exact congrArg (fun x => some (JvmVal.i32 x)) (by
      simpa only [hc, Bool.false_eq_true, ↓reduceIte] using rect_or4_u32 false (t == rectPosInf) (r == rectPosInf) (b == rectPosInf))
  · have hcmp : (if l < Float32.ofBits 2139095040 then (4294967295 : UInt32)
        else if l == Float32.ofBits 2139095040 then 0 else 1) = 0 :=
      beq_iff_eq.mp (by rw [rect_f32_fcmpg_eq0]; exact hc)
    rw [Jvm.runJvmResFast_ifne_fallthrough (hooks := rectHooks) (h := hcmp)]
    jvm_step_n 2; dsimp only
    have htail := h8 16 1
    dsimp only [Rect_isInfinite_prog, List.drop, h0, rectHeap, rectObj, locs0] at htail ⊢
    rw [htail]
    unfold rectIsInfinite; dsimp only [u2, u3, u4]
    exact congrArg (fun x => some (JvmVal.i32 x)) (by
      simpa only [hc, Bool.false_eq_true, ↓reduceIte] using rect_or4_u32 true (t == rectPosInf) (r == rectPosInf) (b == rectPosInf))

theorem rect_isInfinite_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 5 Rect_isInfinite_annotations_prog (rectInitState []) =
        some (.unit, endSt) := by
  jvm_prove

theorem rect_isFinite_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 60 Rect_isFinite_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.i32 (if rectIsFinite l t r b then 1 else 0), endSt) := by
  apply rect_exists_of_fast_fst rfl
  let locs0 : Nat → RectVal := Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 0)
  let h0 := rectHeap l t r b
  let u2 : UInt32 := if rectFastIsFinite t then 1 else 0
  let u3 : UInt32 := if rectFastIsFinite r then 1 else 0
  let u4 : UInt32 := if rectFastIsFinite b then 1 else 0
  have h32 : ∀ (f : Nat) (acc : UInt32),
      (Jvm.runJvmResFast rectHooks (f + 11) Rect_isFinite_prog 32 (Rect_isFinite_prog.drop 32)
        ⟨32, [.i32 acc], locs0, h0, ()⟩).map Prod.fst = some (.i32 (acc &&& u4)) := by
    intro f acc
    dsimp only [Rect_isFinite_prog, List.drop, h0, rectHeap, rectObj, locs0]
    jvm_auto_step; dsimp only
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (rectFastIsFinite b))) (fun hc => ?_) (fun hc => ?_)
    · have hcmp : (2139095040 : UInt32).toBitVec.sle (b.toBits &&& 2147483647).toBitVec = true := by
        rw [rect_u32_mask_lt_iff_sle]; unfold rectFastIsFinite at hc; simp [hc]
      rw [rect_runRes_if_icmpge_branch hcmp]
      dsimp only [Rect_isFinite_prog, List.drop]
      jvm_auto_step
      exact congrArg (fun x => some (JvmVal.i32 (acc &&& x))) (by dsimp only [u4]; simp [hc])
    · have hcmp : (2139095040 : UInt32).toBitVec.sle (b.toBits &&& 2147483647).toBitVec = false := by
        rw [rect_u32_mask_lt_iff_sle]; unfold rectFastIsFinite at hc; simp [hc]
      rw [rect_runRes_if_icmpge_fallthrough hcmp]
      jvm_auto_step
      exact congrArg (fun x => some (JvmVal.i32 (acc &&& x))) (by dsimp only [u4]; simp [hc])
  have h21 : ∀ (f : Nat) (acc : UInt32),
      (Jvm.runJvmResFast rectHooks (f + 22) Rect_isFinite_prog 21 (Rect_isFinite_prog.drop 21)
        ⟨21, [.i32 acc], locs0, h0, ()⟩).map Prod.fst = some (.i32 ((acc &&& u3) &&& u4)) := by
    intro f acc
    dsimp only [Rect_isFinite_prog, List.drop, h0, rectHeap, rectObj, locs0]
    jvm_auto_step; dsimp only
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (rectFastIsFinite r))) (fun hc => ?_) (fun hc => ?_)
    · have hcmp : (2139095040 : UInt32).toBitVec.sle (r.toBits &&& 2147483647).toBitVec = true := by
        rw [rect_u32_mask_lt_iff_sle]; unfold rectFastIsFinite at hc; simp [hc]
      rw [rect_runRes_if_icmpge_branch hcmp]
      dsimp only [Rect_isFinite_prog, List.drop]
      jvm_step_n 2; dsimp only
      have htail := h32 (f + 2) (acc &&& 0)
      dsimp only [Rect_isFinite_prog, List.drop, h0, rectHeap, rectObj, locs0] at htail ⊢
      rw [htail]; dsimp only [u3]; simp [hc]
    · have hcmp : (2139095040 : UInt32).toBitVec.sle (r.toBits &&& 2147483647).toBitVec = false := by
        rw [rect_u32_mask_lt_iff_sle]; unfold rectFastIsFinite at hc; simp [hc]
      rw [rect_runRes_if_icmpge_fallthrough hcmp]
      jvm_step_n 3; dsimp only
      have htail := h32 (f + 1) (acc &&& 1)
      dsimp only [Rect_isFinite_prog, List.drop, h0, rectHeap, rectObj, locs0] at htail ⊢
      rw [htail]; dsimp only [u3]; simp [hc]
  have h10 : ∀ (f : Nat) (acc : UInt32),
      (Jvm.runJvmResFast rectHooks (f + 33) Rect_isFinite_prog 10 (Rect_isFinite_prog.drop 10)
        ⟨10, [.i32 acc], locs0, h0, ()⟩).map Prod.fst =
      some (.i32 (((acc &&& u2) &&& u3) &&& u4)) := by
    intro f acc
    dsimp only [Rect_isFinite_prog, List.drop, h0, rectHeap, rectObj, locs0]
    jvm_auto_step; dsimp only
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (rectFastIsFinite t))) (fun hc => ?_) (fun hc => ?_)
    · have hcmp : (2139095040 : UInt32).toBitVec.sle (t.toBits &&& 2147483647).toBitVec = true := by
        rw [rect_u32_mask_lt_iff_sle]; unfold rectFastIsFinite at hc; simp [hc]
      rw [rect_runRes_if_icmpge_branch hcmp]
      dsimp only [Rect_isFinite_prog, List.drop]
      jvm_step_n 2; dsimp only
      have htail := h21 (f + 2) (acc &&& 0)
      dsimp only [Rect_isFinite_prog, List.drop, h0, rectHeap, rectObj, locs0] at htail ⊢
      rw [htail]; dsimp only [u2]; simp [hc]
    · have hcmp : (2139095040 : UInt32).toBitVec.sle (t.toBits &&& 2147483647).toBitVec = false := by
        rw [rect_u32_mask_lt_iff_sle]; unfold rectFastIsFinite at hc; simp [hc]
      rw [rect_runRes_if_icmpge_fallthrough hcmp]
      jvm_step_n 3; dsimp only
      have htail := h21 (f + 1) (acc &&& 1)
      dsimp only [Rect_isFinite_prog, List.drop, h0, rectHeap, rectObj, locs0] at htail ⊢
      rw [htail]; dsimp only [u2]; simp [hc]
  dsimp only [rectInitState, Jvm.initJvmState, List.foldl, rectHeap, rectObj]
  jvm_auto_step; dsimp only
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (rectFastIsFinite l))) (fun hc => ?_) (fun hc => ?_)
  · have hcmp : (2139095040 : UInt32).toBitVec.sle (l.toBits &&& 2147483647).toBitVec = true := by
      rw [rect_u32_mask_lt_iff_sle]; unfold rectFastIsFinite at hc; simp [hc]
    rw [rect_runRes_if_icmpge_branch hcmp]
    dsimp only [Rect_isFinite_prog, List.drop]
    jvm_step_n 1; dsimp only
    have htail := h10 19 0
    dsimp only [Rect_isFinite_prog, List.drop, h0, rectHeap, rectObj, locs0] at htail ⊢
    rw [htail]
    unfold rectIsFinite; dsimp only [u2, u3, u4]
    exact congrArg (fun x => some (JvmVal.i32 x)) (by
      simpa only [hc, Bool.false_eq_true, ↓reduceIte] using rect_and4_u32 false (rectFastIsFinite t) (rectFastIsFinite r) (rectFastIsFinite b))
  · have hcmp : (2139095040 : UInt32).toBitVec.sle (l.toBits &&& 2147483647).toBitVec = false := by
      rw [rect_u32_mask_lt_iff_sle]; unfold rectFastIsFinite at hc; simp [hc]
    rw [rect_runRes_if_icmpge_fallthrough hcmp]
    jvm_step_n 2; dsimp only
    have htail := h10 18 1
    dsimp only [Rect_isFinite_prog, List.drop, h0, rectHeap, rectObj, locs0] at htail ⊢
    rw [htail]
    unfold rectIsFinite; dsimp only [u2, u3, u4]
    exact congrArg (fun x => some (JvmVal.i32 x)) (by
      simpa only [hc, Bool.false_eq_true, ↓reduceIte] using rect_and4_u32 true (rectFastIsFinite t) (rectFastIsFinite r) (rectFastIsFinite b))

theorem rect_isFinite_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 5 Rect_isFinite_annotations_prog (rectInitState []) =
        some (.unit, endSt) := by
  jvm_prove

theorem rect_isEmpty_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 30 Rect_isEmpty_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.i32 (if rectIsEmpty l t r b then 1 else 0), endSt) := by
  apply rect_exists_of_fast_fst rfl
  let locs0 : Nat → RectVal := Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 0)
  let h0 := rectHeap l t r b
  let u2 : UInt32 := if decide (b ≤ t) then 1 else 0
  have h9 : ∀ (f : Nat) (acc : UInt32),
      (Jvm.runJvmResFast rectHooks (f + 10) Rect_isEmpty_prog 9 (Rect_isEmpty_prog.drop 9)
        ⟨9, [.i32 acc], locs0, h0, ()⟩).map Prod.fst = some (.i32 (acc ||| u2)) := by
    intro f acc
    dsimp only [Rect_isEmpty_prog, List.drop, h0, rectHeap, rectObj, locs0]
    jvm_auto_step; dsimp only
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (decide (b ≤ t)))) (fun hc => ?_) (fun hc => ?_)
    · have hcmp : (if b < t then (1 : UInt32) else if t == b then 0 else 4294967295).toBitVec.slt 0#32 = true := by
        rw [rect_f32_fcmpl_slt0]; simp [hc]
      rw [Jvm.runJvmResFast_iflt_branch (hooks := rectHooks) (h := hcmp)]
      dsimp only [Rect_isEmpty_prog, List.drop]
      jvm_auto_step
      exact congrArg (fun x => some (JvmVal.i32 (acc ||| x))) (by dsimp only [u2]; simp [hc])
    · have hcmp : (if b < t then (1 : UInt32) else if t == b then 0 else 4294967295).toBitVec.slt 0#32 = false := by
        rw [rect_f32_fcmpl_slt0]; simp [hc]
      rw [Jvm.runJvmResFast_iflt_fallthrough (hooks := rectHooks) (h := hcmp)]
      jvm_auto_step
      exact congrArg (fun x => some (JvmVal.i32 (acc ||| x))) (by dsimp only [u2]; simp [hc])
  dsimp only [rectInitState, Jvm.initJvmState, List.foldl, rectHeap, rectObj]
  jvm_auto_step; dsimp only
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (decide (r ≤ l)))) (fun hc => ?_) (fun hc => ?_)
  · have hcmp : (if r < l then (1 : UInt32) else if l == r then 0 else 4294967295).toBitVec.slt 0#32 = true := by
      rw [rect_f32_fcmpl_slt0]; simp [hc]
    rw [Jvm.runJvmResFast_iflt_branch (hooks := rectHooks) (h := hcmp)]
    dsimp only [Rect_isEmpty_prog, List.drop]
    jvm_step_n 1; dsimp only
    have htail := h9 13 0
    dsimp only [Rect_isEmpty_prog, List.drop, h0, rectHeap, rectObj, locs0] at htail ⊢
    rw [htail]
    unfold rectIsEmpty; dsimp only [u2]
    exact congrArg (fun x => some (JvmVal.i32 x)) (by
      simpa only [hc, Bool.false_eq_true, ↓reduceIte] using rect_or2_u32 false (decide (b ≤ t)))
  · have hcmp : (if r < l then (1 : UInt32) else if l == r then 0 else 4294967295).toBitVec.slt 0#32 = false := by
      rw [rect_f32_fcmpl_slt0]; simp [hc]
    rw [Jvm.runJvmResFast_iflt_fallthrough (hooks := rectHooks) (h := hcmp)]
    jvm_step_n 2; dsimp only
    have htail := h9 12 1
    dsimp only [Rect_isEmpty_prog, List.drop, h0, rectHeap, rectObj, locs0] at htail ⊢
    rw [htail]
    unfold rectIsEmpty; dsimp only [u2]
    exact congrArg (fun x => some (JvmVal.i32 x)) (by
      simpa only [hc, Bool.false_eq_true, ↓reduceIte] using rect_or2_u32 true (decide (b ≤ t)))

theorem rect_isEmpty_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 5 Rect_isEmpty_annotations_prog (rectInitState []) =
        some (.unit, endSt) := by
  jvm_prove

theorem rect_overlaps_equiv (l1 t1 r1 b1 l2 t2 r2 b2 : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 60 Rect_overlaps_prog
        (rectInitState [(0, .heapRef 0), (1, .heapRef 1)]
          (rectTwoHeap l1 t1 r1 b1 l2 t2 r2 b2)) =
        some (.i32 (if rectOverlaps l1 t1 r1 b1 l2 t2 r2 b2 then 1 else 0), endSt) := by
  apply rect_exists_of_fast_fst rfl
  let locs0 : Nat → RectVal :=
    Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 0)) 1 (.heapRef 1)
  let h0 := rectTwoHeap l1 t1 r1 b1 l2 t2 r2 b2
  let u2 : UInt32 := if decide (l2 < r1) then 1 else 0
  let u3 : UInt32 := if decide (t1 < b2) then 1 else 0
  let u4 : UInt32 := if decide (t2 < b1) then 1 else 0
  have h29 : ∀ (f : Nat) (acc : UInt32),
      (Jvm.runJvmResFast rectHooks (f + 10) Rect_overlaps_prog 29 (Rect_overlaps_prog.drop 29)
        ⟨29, [.i32 acc], locs0, h0, ()⟩).map Prod.fst = some (.i32 (acc &&& u4)) := by
    intro f acc
    dsimp only [Rect_overlaps_prog, List.drop, h0, rectTwoHeap, rectObj, locs0]
    jvm_auto_step; dsimp only
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (decide (t2 < b1)))) (fun hc => ?_) (fun hc => ?_)
    · have hcmp : (0#32).sle (if t2 < b1 then (4294967295 : UInt32) else if t2 == b1 then 0 else 1).toBitVec = true := by
        rw [rect_f32_fcmpg_sge0]; simp [hc]
      rw [rect_runRes_ifge_branch hcmp]
      dsimp only [Rect_overlaps_prog, List.drop]
      jvm_auto_step
      exact congrArg (fun x => some (JvmVal.i32 (acc &&& x))) (by dsimp only [u4]; simp [hc])
    · have hcmp : (0#32).sle (if t2 < b1 then (4294967295 : UInt32) else if t2 == b1 then 0 else 1).toBitVec = false := by
        rw [rect_f32_fcmpg_sge0]; simp [hc]
      rw [rect_runRes_ifge_fallthrough hcmp]
      jvm_auto_step
      exact congrArg (fun x => some (JvmVal.i32 (acc &&& x))) (by dsimp only [u4]; simp [hc])
  have h19 : ∀ (f : Nat) (acc : UInt32),
      (Jvm.runJvmResFast rectHooks (f + 20) Rect_overlaps_prog 19 (Rect_overlaps_prog.drop 19)
        ⟨19, [.i32 acc], locs0, h0, ()⟩).map Prod.fst = some (.i32 ((acc &&& u3) &&& u4)) := by
    intro f acc
    dsimp only [Rect_overlaps_prog, List.drop, h0, rectTwoHeap, rectObj, locs0]
    jvm_auto_step; dsimp only
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (decide (t1 < b2)))) (fun hc => ?_) (fun hc => ?_)
    · have hcmp : (0#32).sle (if t1 < b2 then (4294967295 : UInt32) else if t1 == b2 then 0 else 1).toBitVec = true := by
        rw [rect_f32_fcmpg_sge0]; simp [hc]
      rw [rect_runRes_ifge_branch hcmp]
      dsimp only [Rect_overlaps_prog, List.drop]
      jvm_step_n 2; dsimp only
      have htail := h29 (f + 2) (acc &&& 0)
      dsimp only [Rect_overlaps_prog, List.drop, h0, rectTwoHeap, rectObj, locs0] at htail ⊢
      rw [htail]; dsimp only [u3]; simp [hc]
    · have hcmp : (0#32).sle (if t1 < b2 then (4294967295 : UInt32) else if t1 == b2 then 0 else 1).toBitVec = false := by
        rw [rect_f32_fcmpg_sge0]; simp [hc]
      rw [rect_runRes_ifge_fallthrough hcmp]
      jvm_step_n 3; dsimp only
      have htail := h29 (f + 1) (acc &&& 1)
      dsimp only [Rect_overlaps_prog, List.drop, h0, rectTwoHeap, rectObj, locs0] at htail ⊢
      rw [htail]; dsimp only [u3]; simp [hc]
  have h9 : ∀ (f : Nat) (acc : UInt32),
      (Jvm.runJvmResFast rectHooks (f + 30) Rect_overlaps_prog 9 (Rect_overlaps_prog.drop 9)
        ⟨9, [.i32 acc], locs0, h0, ()⟩).map Prod.fst =
      some (.i32 (((acc &&& u2) &&& u3) &&& u4)) := by
    intro f acc
    dsimp only [Rect_overlaps_prog, List.drop, h0, rectTwoHeap, rectObj, locs0]
    jvm_auto_step; dsimp only
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (decide (l2 < r1)))) (fun hc => ?_) (fun hc => ?_)
    · have hcmp : (0#32).sle (if l2 < r1 then (4294967295 : UInt32) else if l2 == r1 then 0 else 1).toBitVec = true := by
        rw [rect_f32_fcmpg_sge0]; simp [hc]
      rw [rect_runRes_ifge_branch hcmp]
      dsimp only [Rect_overlaps_prog, List.drop]
      jvm_step_n 2; dsimp only
      have htail := h19 (f + 2) (acc &&& 0)
      dsimp only [Rect_overlaps_prog, List.drop, h0, rectTwoHeap, rectObj, locs0] at htail ⊢
      rw [htail]; dsimp only [u2]; simp [hc]
    · have hcmp : (0#32).sle (if l2 < r1 then (4294967295 : UInt32) else if l2 == r1 then 0 else 1).toBitVec = false := by
        rw [rect_f32_fcmpg_sge0]; simp [hc]
      rw [rect_runRes_ifge_fallthrough hcmp]
      jvm_step_n 3; dsimp only
      have htail := h19 (f + 1) (acc &&& 1)
      dsimp only [Rect_overlaps_prog, List.drop, h0, rectTwoHeap, rectObj, locs0] at htail ⊢
      rw [htail]; dsimp only [u2]; simp [hc]
  dsimp only [rectInitState, Jvm.initJvmState, List.foldl, rectTwoHeap, rectObj]
  jvm_auto_step; dsimp only
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (decide (l1 < r2)))) (fun hc => ?_) (fun hc => ?_)
  · have hcmp : (0#32).sle (if l1 < r2 then (4294967295 : UInt32) else if l1 == r2 then 0 else 1).toBitVec = true := by
      rw [rect_f32_fcmpg_sge0]; simp [hc]
    rw [rect_runRes_ifge_branch hcmp]
    dsimp only [Rect_overlaps_prog, List.drop]
    jvm_step_n 1; dsimp only
    have htail := h9 23 0
    dsimp only [Rect_overlaps_prog, List.drop, h0, rectTwoHeap, rectObj, locs0] at htail ⊢
    rw [htail]
    unfold rectOverlaps; dsimp only [u2, u3, u4]
    exact congrArg (fun x => some (JvmVal.i32 x)) (by
      simpa only [hc, Bool.false_eq_true, ↓reduceIte] using rect_and4_u32 false (decide (l2 < r1)) (decide (t1 < b2)) (decide (t2 < b1)))
  · have hcmp : (0#32).sle (if l1 < r2 then (4294967295 : UInt32) else if l1 == r2 then 0 else 1).toBitVec = false := by
      rw [rect_f32_fcmpg_sge0]; simp [hc]
    rw [rect_runRes_ifge_fallthrough hcmp]
    jvm_step_n 2; dsimp only
    have htail := h9 22 1
    dsimp only [Rect_overlaps_prog, List.drop, h0, rectTwoHeap, rectObj, locs0] at htail ⊢
    rw [htail]
    unfold rectOverlaps; dsimp only [u2, u3, u4]
    exact congrArg (fun x => some (JvmVal.i32 x)) (by
      simpa only [hc, Bool.false_eq_true, ↓reduceIte] using rect_and4_u32 true (decide (l2 < r1)) (decide (t1 < b2)) (decide (t2 < b1)))

theorem rect_contains_equiv (l t r b : Float32) (offset : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 100 Rect_contains_prog
        (rectInitState [(0, .heapRef 0), (1, .i64 offset)] (rectHeap l t r b)) =
        some (.i32 (if rectContains l t r b offset then 1 else 0), endSt) := by
  apply rect_exists_of_fast_fst rfl
  let h0 := rectHeap l t r b
  let xBits : UInt32 := (UInt64.ofBitVec (offset.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32
  let yBits : UInt32 := (offset &&& 4294967295).toUInt32
  let x : Float32 := Float32.ofBits xBits
  let y : Float32 := Float32.ofBits yBits
  let locs40 : Nat → RectVal :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (fun _ => .i32 0) 0 (.heapRef 0)) 1 (.i64 offset))
          4 (.i64 offset)) 6 (.i32 0)) 7 (.i64 offset)) 9 (.i32 0)) 10 (.i32 xBits))
          11 (.i32 0)) 3 (.f32 x))
          5 (.i64 offset)) 7 (.i32 0)) 8 (.i64 offset)) 10 (.i32 0)) 11 (.i32 yBits))
          12 (.i32 0)) 4 (.f32 y)
  let u2 : UInt32 := if decide (x < r) then 1 else 0
  let u3 : UInt32 := if decide (t ≤ y) then 1 else 0
  let u4 : UInt32 := if decide (y < b) then 1 else 0
  have h66 : ∀ (f : Nat) (acc : UInt32),
      (Jvm.runJvmResFast rectHooks (f + 9) Rect_contains_prog 66 (Rect_contains_prog.drop 66)
        ⟨66, [.i32 acc], locs40, h0, ()⟩).map Prod.fst = some (.i32 (acc &&& u4)) := by
    intro f acc
    dsimp only [Rect_contains_prog, List.drop, h0, rectHeap, rectObj, locs40]
    jvm_auto_step; dsimp only
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (decide (y < b)))) (fun hc => ?_) (fun hc => ?_)
    · have hcmp : (0#32).sle (if y < b then (4294967295 : UInt32) else if y == b then 0 else 1).toBitVec = true := by
        rw [rect_f32_fcmpg_sge0]; simp [hc]
      rw [rect_runRes_ifge_branch hcmp]
      dsimp only [Rect_contains_prog, List.drop]
      jvm_auto_step
      exact congrArg (fun v => some (JvmVal.i32 (acc &&& v))) (by dsimp only [u4]; simp [hc])
    · have hcmp : (0#32).sle (if y < b then (4294967295 : UInt32) else if y == b then 0 else 1).toBitVec = false := by
        rw [rect_f32_fcmpg_sge0]; simp [hc]
      rw [rect_runRes_ifge_fallthrough hcmp]
      jvm_auto_step
      exact congrArg (fun v => some (JvmVal.i32 (acc &&& v))) (by dsimp only [u4]; simp [hc])
  have h57 : ∀ (f : Nat) (acc : UInt32),
      (Jvm.runJvmResFast rectHooks (f + 18) Rect_contains_prog 57 (Rect_contains_prog.drop 57)
        ⟨57, [.i32 acc], locs40, h0, ()⟩).map Prod.fst = some (.i32 ((acc &&& u3) &&& u4)) := by
    intro f acc
    dsimp only [Rect_contains_prog, List.drop, h0, rectHeap, rectObj, locs40]
    jvm_auto_step; dsimp only
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (decide (t ≤ y)))) (fun hc => ?_) (fun hc => ?_)
    · have hcmp : (if t < y then (1 : UInt32) else if y == t then 0 else 4294967295).toBitVec.slt 0#32 = true := by
        rw [rect_f32_fcmpl_slt0]; simp [hc]
      rw [Jvm.runJvmResFast_iflt_branch (hooks := rectHooks) (h := hcmp)]
      dsimp only [Rect_contains_prog, List.drop]
      jvm_step_n 2; dsimp only
      have htail := h66 (f + 2) (acc &&& 0)
      dsimp only [Rect_contains_prog, List.drop, h0, rectHeap, rectObj, locs40] at htail ⊢
      rw [htail]; dsimp only [u3]; simp [hc]
    · have hcmp : (if t < y then (1 : UInt32) else if y == t then 0 else 4294967295).toBitVec.slt 0#32 = false := by
        rw [rect_f32_fcmpl_slt0]; simp [hc]
      rw [Jvm.runJvmResFast_iflt_fallthrough (hooks := rectHooks) (h := hcmp)]
      jvm_step_n 3; dsimp only
      have htail := h66 (f + 1) (acc &&& 1)
      dsimp only [Rect_contains_prog, List.drop, h0, rectHeap, rectObj, locs40] at htail ⊢
      rw [htail]; dsimp only [u3]; simp [hc]
  have h48 : ∀ (f : Nat) (acc : UInt32),
      (Jvm.runJvmResFast rectHooks (f + 27) Rect_contains_prog 48 (Rect_contains_prog.drop 48)
        ⟨48, [.i32 acc], locs40, h0, ()⟩).map Prod.fst =
      some (.i32 (((acc &&& u2) &&& u3) &&& u4)) := by
    intro f acc
    dsimp only [Rect_contains_prog, List.drop, h0, rectHeap, rectObj, locs40]
    jvm_auto_step; dsimp only
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (decide (x < r)))) (fun hc => ?_) (fun hc => ?_)
    · have hcmp : (0#32).sle (if x < r then (4294967295 : UInt32) else if x == r then 0 else 1).toBitVec = true := by
        rw [rect_f32_fcmpg_sge0]; simp [hc]
      rw [rect_runRes_ifge_branch hcmp]
      dsimp only [Rect_contains_prog, List.drop]
      jvm_step_n 2; dsimp only
      have htail := h57 (f + 2) (acc &&& 0)
      dsimp only [Rect_contains_prog, List.drop, h0, rectHeap, rectObj, locs40] at htail ⊢
      rw [htail]; dsimp only [u2]; simp [hc]
    · have hcmp : (0#32).sle (if x < r then (4294967295 : UInt32) else if x == r then 0 else 1).toBitVec = false := by
        rw [rect_f32_fcmpg_sge0]; simp [hc]
      rw [rect_runRes_ifge_fallthrough hcmp]
      jvm_step_n 3; dsimp only
      have htail := h57 (f + 1) (acc &&& 1)
      dsimp only [Rect_contains_prog, List.drop, h0, rectHeap, rectObj, locs40] at htail ⊢
      rw [htail]; dsimp only [u2]; simp [hc]
  dsimp only [rectInitState, Jvm.initJvmState, List.foldl, rectHeap, rectObj]
  jvm_auto_step; dsimp only
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (decide (l ≤ x)))) (fun hc => ?_) (fun hc => ?_)
  · have hcmp : (if l < x then (1 : UInt32) else if x == l then 0 else 4294967295).toBitVec.slt 0#32 = true := by
      rw [rect_f32_fcmpl_slt0]; simp [hc]
    rw [Jvm.runJvmResFast_iflt_branch (hooks := rectHooks) (h := hcmp)]
    dsimp only [Rect_contains_prog, List.drop]
    jvm_step_n 1; dsimp only
    have htail := h48 27 0
    dsimp only [Rect_contains_prog, List.drop, h0, rectHeap, rectObj, locs40, x, y, xBits, yBits] at htail ⊢
    refine Eq.trans ?_ (Eq.trans htail ?_)
    · rfl
    have hx : x = ComposeLife.ExternalDeps.Model.unpackHighF32 offset := by
      dsimp only [x, xBits, ComposeLife.ExternalDeps.Model.unpackHighF32]
      rw [rect_lshr32_toUInt32]
    have hy : y = ComposeLife.ExternalDeps.Model.unpackLowF32 offset := by
      dsimp only [y, yBits, ComposeLife.ExternalDeps.Model.unpackLowF32]
      rw [rect_and_low32_toUInt32]
    unfold rectContains; dsimp only [u2, u3, u4]
    rw [← hx, ← hy]
    exact congrArg (fun v => some (JvmVal.i32 v)) (by
      simpa only [hc, Bool.false_eq_true, ↓reduceIte] using rect_and4_u32 false (decide (x < r)) (decide (t ≤ y)) (decide (y < b)))
  · have hcmp : (if l < x then (1 : UInt32) else if x == l then 0 else 4294967295).toBitVec.slt 0#32 = false := by
      rw [rect_f32_fcmpl_slt0]; simp [hc]
    rw [Jvm.runJvmResFast_iflt_fallthrough (hooks := rectHooks) (h := hcmp)]
    jvm_step_n 2; dsimp only
    have htail := h48 26 1
    dsimp only [Rect_contains_prog, List.drop, h0, rectHeap, rectObj, locs40, x, y, xBits, yBits] at htail ⊢
    refine Eq.trans ?_ (Eq.trans htail ?_)
    · rfl
    have hx : x = ComposeLife.ExternalDeps.Model.unpackHighF32 offset := by
      dsimp only [x, xBits, ComposeLife.ExternalDeps.Model.unpackHighF32]
      rw [rect_lshr32_toUInt32]
    have hy : y = ComposeLife.ExternalDeps.Model.unpackLowF32 offset := by
      dsimp only [y, yBits, ComposeLife.ExternalDeps.Model.unpackLowF32]
      rw [rect_and_low32_toUInt32]
    unfold rectContains; dsimp only [u2, u3, u4]
    rw [← hx, ← hy]
    exact congrArg (fun v => some (JvmVal.i32 v)) (by
      simpa only [hc, Bool.false_eq_true, ↓reduceIte] using rect_and4_u32 true (decide (x < r)) (decide (t ≤ y)) (decide (y < b)))

/-! ### Transformations & dimensions (9 methods) -/

theorem rect_translate_equiv (l t r b : Float32) (offset : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 120 Rect_translate_prog
        (rectInitState [(0, .heapRef 0), (1, .i64 offset)] (rectHeap l t r b)) =
        some (.heapRef 1, endSt) ∧
      rectReadFields? endSt.jvmHeap (.heapRef 1) =
        some (l + ComposeLife.ExternalDeps.Model.unpackHighF32 offset,
              t + ComposeLife.ExternalDeps.Model.unpackLowF32 offset,
              r + ComposeLife.ExternalDeps.Model.unpackHighF32 offset,
              b + ComposeLife.ExternalDeps.Model.unpackLowF32 offset) := by
  unfold ComposeLife.ExternalDeps.Model.unpackHighF32 ComposeLife.ExternalDeps.Model.unpackLowF32
  rw [← rect_lshr32_toUInt32 offset, ← rect_and_low32_toUInt32 offset]
  jvm_prove

theorem rect_translate_1_equiv (l t r b dx dy : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 30 Rect_translate_1_prog
        (rectInitState [(0, .heapRef 0), (1, .f32 dx), (2, .f32 dy)] (rectHeap l t r b)) =
        some (.heapRef 1, endSt) ∧
      rectReadFields? endSt.jvmHeap (.heapRef 1) =
        some (l + dx, t + dy, r + dx, b + dy) := by
  jvm_prove

theorem rect_inflate_equiv (l t r b delta : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 30 Rect_inflate_prog
        (rectInitState [(0, .heapRef 0), (1, .f32 delta)] (rectHeap l t r b)) =
        some (.heapRef 1, endSt) ∧
      rectReadFields? endSt.jvmHeap (.heapRef 1) =
        some (l - delta, t - delta, r + delta, b + delta) := by
  jvm_prove

theorem rect_deflate_equiv (l t r b delta : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 15 Rect_deflate_prog
        (rectInitState [(0, .heapRef 0), (1, .f32 delta)] (rectHeap l t r b)) =
        some (.heapRef 1, endSt) ∧
      rectReadFields? endSt.jvmHeap (.heapRef 1) =
        some (l - (-delta), t - (-delta), r + (-delta), b + (-delta)) := by
  jvm_prove

theorem rect_intersect_equiv (l1 t1 r1 b1 l2 t2 r2 b2 : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 35 Rect_intersect_prog
        (rectInitState [(0, .heapRef 0), (1, .heapRef 1)] (rectTwoHeap l1 t1 r1 b1 l2 t2 r2 b2)) =
        some (.heapRef 2, endSt) ∧
      rectReadFields? endSt.jvmHeap (.heapRef 2) =
        some (rectJavaMathMaxF32 l1 l2, rectJavaMathMaxF32 t1 t2,
              rectJavaMathMinF32 r1 r2, rectJavaMathMinF32 b1 b2) := by
  jvm_prove

theorem rect_intersect_1_equiv (l t r b ol ot or_ ob : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 35 Rect_intersect_1_prog
        (rectInitState [(0, .heapRef 0), (1, .f32 ol), (2, .f32 ot), (3, .f32 or_), (4, .f32 ob)]
          (rectHeap l t r b)) =
        some (.heapRef 1, endSt) ∧
      rectReadFields? endSt.jvmHeap (.heapRef 1) =
        some (rectJavaMathMaxF32 l ol, rectJavaMathMaxF32 t ot,
              rectJavaMathMinF32 r or_, rectJavaMathMinF32 b ob) := by
  jvm_prove

theorem rect_getMinDimension_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 35 Rect_getMinDimension_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.f32 (rectJavaMathMinF32 (rectJavaMathAbsF32 (r - l)) (rectJavaMathAbsF32 (b - t))),
          endSt) := by
  jvm_prove

theorem rect_getMaxDimension_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 35 Rect_getMaxDimension_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.f32 (rectJavaMathMaxF32 (rectJavaMathAbsF32 (r - l)) (rectJavaMathAbsF32 (b - t))),
          endSt) := by
  jvm_prove

/-! ### Corner & center `Offset` getters (9 methods) -/

theorem rect_getTopLeft_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 45 Rect_getTopLeft_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packFloatPair l t), endSt) := by
  rw [← rect_packFloatPair_eq]
  jvm_prove

theorem rect_getTopCenter_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 60 Rect_getTopCenter_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packFloatPair (l + (r - l) / rectTwo) t),
          endSt) := by
  rw [← rect_packFloatPair_eq]
  dsimp only [rectTwo]
  jvm_prove

theorem rect_getTopRight_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 45 Rect_getTopRight_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packFloatPair r t), endSt) := by
  rw [← rect_packFloatPair_eq]
  jvm_prove

theorem rect_getCenterLeft_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 60 Rect_getCenterLeft_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packFloatPair l (t + (b - t) / rectTwo)),
          endSt) := by
  rw [← rect_packFloatPair_eq]
  dsimp only [rectTwo]
  jvm_prove

theorem rect_getCenter_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 70 Rect_getCenter_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packFloatPair
          (l + (r - l) / rectTwo) (t + (b - t) / rectTwo)), endSt) := by
  rw [← rect_packFloatPair_eq]
  dsimp only [rectTwo]
  jvm_prove

theorem rect_getCenterRight_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 60 Rect_getCenterRight_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packFloatPair r (t + (b - t) / rectTwo)),
          endSt) := by
  rw [← rect_packFloatPair_eq]
  dsimp only [rectTwo]
  jvm_prove

theorem rect_getBottomLeft_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 45 Rect_getBottomLeft_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packFloatPair l b), endSt) := by
  rw [← rect_packFloatPair_eq]
  jvm_prove

theorem rect_getBottomCenter_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 60 Rect_getBottomCenter_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packFloatPair (l + (r - l) / rectTwo) b),
          endSt) := by
  rw [← rect_packFloatPair_eq]
  dsimp only [rectTwo]
  jvm_prove

theorem rect_getBottomRight_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 45 Rect_getBottomRight_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packFloatPair r b), endSt) := by
  rw [← rect_packFloatPair_eq]
  jvm_prove

/-! ### `toString`, `copy`, `copy$default`, `hashCode`, `equals`, static `Zero` & `<clinit>` -/

private theorem rect_concat_ltrb_str (sl st sr sb : String) :
    String.singleton 'R' ++ (String.singleton 'e' ++ (String.singleton 'c' ++
      (String.singleton 't' ++ (String.singleton '.' ++ (String.singleton 'f' ++
      (String.singleton 'r' ++ (String.singleton 'o' ++ (String.singleton 'm' ++
      (String.singleton 'L' ++ (String.singleton 'T' ++ (String.singleton 'R' ++
      (String.singleton 'B' ++ (String.singleton '(' ++
      (sl ++ (String.singleton ',' ++ (String.singleton ' ' ++
      (st ++ (String.singleton ',' ++ (String.singleton ' ' ++
      (sr ++ (String.singleton ',' ++ (String.singleton ' ' ++
      (sb ++ (String.singleton ')' ++ "")))))))))))))))))))))))) =
      "Rect.fromLTRB(" ++ sl ++ ", " ++ st ++ ", " ++ sr ++ ", " ++ sb ++ ")" := by
  simp only [String.singleton, String.append_empty, String.append_assoc]
  rfl

theorem rect_toString_equiv (toStringAsFixed : Float32 → UInt32 → String) (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes (mkRectHooks toStringAsFixed) 30 Rect_toString_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.str (rectToString toStringAsFixed l t r b), endSt) := by
  unfold rectToString
  jvm_to_fast
  dsimp only [rectInitState, Jvm.initJvmState]
  jvm_auto_step
  exact congrArg (fun s => some (Jvm.JvmVal.str s, _))
    (rect_concat_ltrb_str (toStringAsFixed l 1) (toStringAsFixed t 1)
      (toStringAsFixed r 1) (toStringAsFixed b 1))

theorem rect_copy_equiv (l0 t0 r0 b0 l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 15 Rect_copy_prog
        (rectInitState [(0, .heapRef 0), (1, .f32 l), (2, .f32 t), (3, .f32 r), (4, .f32 b)]
          (rectHeap l0 t0 r0 b0)) =
        some (.heapRef 1, endSt) ∧
      rectReadFields? endSt.jvmHeap (.heapRef 1) = some (l, t, r, b) := by
  jvm_prove

private def rectCopyDefLocs (vl vt vr vb : Float32) (mask : UInt32) : Nat → RectVal :=
  Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (fun _ => .i32 0) 0 (.heapRef 0)) 1 (.f32 vl)) 2 (.f32 vt)) 3 (.f32 vr))
    4 (.f32 vb)) 5 (.i32 mask)

private theorem rect_copy_default_pc28 (l0 t0 r0 b0 vl vt vr vb : Float32) (mask : UInt32)
    (f : Nat) :
    (Jvm.runJvmResFast rectHooks (f + 7) Rect_copy_default_prog 28 (Rect_copy_default_prog.drop 28)
      ⟨28, [], rectCopyDefLocs vl vt vr vb mask, rectHeap l0 t0 r0 b0, ()⟩).map
      (fun p => (p.1, rectReadFields? p.2.jvmHeap (.heapRef 1))) =
    some (.heapRef 1, some (vl, vt, vr, vb)) := by
  dsimp only [Rect_copy_default_prog, List.drop, rectCopyDefLocs, rectHeap, rectObj]
  jvm_auto_step

private theorem rect_copy_default_pc21 (l0 t0 r0 b0 vl vt vr vb : Float32) (mask : UInt32)
    (f : Nat) :
    (Jvm.runJvmResFast rectHooks (f + 14) Rect_copy_default_prog 21 (Rect_copy_default_prog.drop 21)
      ⟨21, [], rectCopyDefLocs vl vt vr vb mask, rectHeap l0 t0 r0 b0, ()⟩).map
      (fun p => (p.1, rectReadFields? p.2.jvmHeap (.heapRef 1))) =
    some (.heapRef 1, some (vl, vt, vr, if (mask &&& 8) == 0 then vb else b0)) := by
  dsimp only [Rect_copy_default_prog, List.drop, rectCopyDefLocs, rectHeap, rectObj]
  jvm_auto_step; dsimp only
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (((mask &&& 8) == 0)))) (fun h8 => ?_) (fun h8 => ?_)
  · simp only [h8, Bool.false_eq_true, ↓reduceIte]
    rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := rectHooks) (h := h8)]
    jvm_auto_step
  · simp only [h8, ↓reduceIte]
    rw [Jvm.runJvmResFast_ifeq_branch (hooks := rectHooks) (h := beq_iff_eq.mp h8)]
    dsimp only [Rect_copy_default_prog, List.drop]
    jvm_auto_step

private theorem rect_copy_default_pc14 (l0 t0 r0 b0 vl vt vr vb : Float32) (mask : UInt32)
    (f : Nat) :
    (Jvm.runJvmResFast rectHooks (f + 21) Rect_copy_default_prog 14 (Rect_copy_default_prog.drop 14)
      ⟨14, [], rectCopyDefLocs vl vt vr vb mask, rectHeap l0 t0 r0 b0, ()⟩).map
      (fun p => (p.1, rectReadFields? p.2.jvmHeap (.heapRef 1))) =
    some (.heapRef 1, some (vl, vt,
      if (mask &&& 4) == 0 then vr else r0,
      if (mask &&& 8) == 0 then vb else b0)) := by
  dsimp only [Rect_copy_default_prog, List.drop, rectCopyDefLocs, rectHeap, rectObj]
  jvm_auto_step; dsimp only
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (((mask &&& 4) == 0)))) (fun h4 => ?_) (fun h4 => ?_)
  · simp only [h4, Bool.false_eq_true, ↓reduceIte]
    rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := rectHooks) (h := h4)]
    jvm_step_n 3; dsimp only
    have hloc : Jvm.setLocal (rectCopyDefLocs vl vt vr vb mask) 3 (.f32 r0) =
        rectCopyDefLocs vl vt r0 vb mask := by
      funext k; dsimp only [rectCopyDefLocs, Jvm.setLocal]
      by_cases k5 : k = 5 <;> by_cases k4 : k = 4 <;> by_cases k3 : k = 3 <;> simp [k5, k4, k3]
    dsimp only [rectCopyDefLocs] at hloc
    rw [hloc]
    exact rect_copy_default_pc21 l0 t0 r0 b0 vl vt r0 vb mask f
  · simp only [h4, ↓reduceIte]
    rw [Jvm.runJvmResFast_ifeq_branch (hooks := rectHooks) (h := beq_iff_eq.mp h4)]
    exact rect_copy_default_pc21 l0 t0 r0 b0 vl vt vr vb mask (f + 3)

private theorem rect_copy_default_pc7 (l0 t0 r0 b0 vl vt vr vb : Float32) (mask : UInt32)
    (f : Nat) :
    (Jvm.runJvmResFast rectHooks (f + 28) Rect_copy_default_prog 7 (Rect_copy_default_prog.drop 7)
      ⟨7, [], rectCopyDefLocs vl vt vr vb mask, rectHeap l0 t0 r0 b0, ()⟩).map
      (fun p => (p.1, rectReadFields? p.2.jvmHeap (.heapRef 1))) =
    some (.heapRef 1, some (vl,
      if (mask &&& 2) == 0 then vt else t0,
      if (mask &&& 4) == 0 then vr else r0,
      if (mask &&& 8) == 0 then vb else b0)) := by
  dsimp only [Rect_copy_default_prog, List.drop, rectCopyDefLocs, rectHeap, rectObj]
  jvm_auto_step; dsimp only
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (((mask &&& 2) == 0)))) (fun h2 => ?_) (fun h2 => ?_)
  · simp only [h2, Bool.false_eq_true, ↓reduceIte]
    rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := rectHooks) (h := h2)]
    jvm_step_n 3; dsimp only
    have hloc : Jvm.setLocal (rectCopyDefLocs vl vt vr vb mask) 2 (.f32 t0) =
        rectCopyDefLocs vl t0 vr vb mask := by
      funext k; dsimp only [rectCopyDefLocs, Jvm.setLocal]
      by_cases k5 : k = 5 <;> by_cases k4 : k = 4 <;> by_cases k3 : k = 3 <;>
        by_cases k2 : k = 2 <;> simp [k5, k4, k3, k2]
    dsimp only [rectCopyDefLocs] at hloc
    rw [hloc]
    exact rect_copy_default_pc14 l0 t0 r0 b0 vl t0 vr vb mask f
  · simp only [h2, ↓reduceIte]
    rw [Jvm.runJvmResFast_ifeq_branch (hooks := rectHooks) (h := beq_iff_eq.mp h2)]
    exact rect_copy_default_pc14 l0 t0 r0 b0 vl vt vr vb mask (f + 3)

theorem rect_copy_default_equiv (l0 t0 r0 b0 l t r b : Float32) (mask : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 50 Rect_copy_default_prog
        (rectInitState
          [(0, .heapRef 0), (1, .f32 l), (2, .f32 t), (3, .f32 r), (4, .f32 b), (5, .i32 mask)]
          (rectHeap l0 t0 r0 b0)) =
        some (.heapRef 1, endSt) ∧
      rectReadFields? endSt.jvmHeap (.heapRef 1) =
        some (if (mask &&& 1) == 0 then l else l0,
              if (mask &&& 2) == 0 then t else t0,
              if (mask &&& 4) == 0 then r else r0,
              if (mask &&& 8) == 0 then b else b0) := by
  let rl := if (mask &&& 1) == 0 then l else l0
  let rt := if (mask &&& 2) == 0 then t else t0
  let rr := if (mask &&& 4) == 0 then r else r0
  let rb := if (mask &&& 8) == 0 then b else b0
  refine Jvm.runJvmRes_exists_of_proj rectHooks 50 Rect_copy_default_prog _ (.heapRef 1)
    (fun s => rectReadFields? s.jvmHeap (.heapRef 1)) (some (rl, rt, rr, rb)) rfl ?_
  dsimp only [rectInitState, Jvm.initJvmState, List.foldl, rectHeap, rectObj]
  jvm_auto_step; dsimp only
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (((mask &&& 1) == 0)))) (fun h1m => ?_) (fun h1m => ?_)
  · rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := rectHooks) (h := h1m)]
    jvm_step_n 3; dsimp only
    have hloc : Jvm.setLocal (rectCopyDefLocs l t r b mask) 1 (.f32 l0) =
        rectCopyDefLocs l0 t r b mask := by
      funext k; dsimp only [rectCopyDefLocs, Jvm.setLocal]
      by_cases k5 : k = 5 <;> by_cases k4 : k = 4 <;> by_cases k3 : k = 3 <;>
        by_cases k2 : k = 2 <;> by_cases k1 : k = 1 <;> simp [k5, k4, k3, k2, k1]
    dsimp only [rectCopyDefLocs] at hloc
    rw [hloc]
    have htail := rect_copy_default_pc7 l0 t0 r0 b0 l0 t r b mask 15
    dsimp only [Rect_copy_default_prog, List.drop, rectCopyDefLocs, rectHeap, rectObj] at htail ⊢
    rw [htail]; simp only [rl, rt, rr, rb, h1m]; rfl
  · rw [Jvm.runJvmResFast_ifeq_branch (hooks := rectHooks) (h := beq_iff_eq.mp h1m)]
    have htail := rect_copy_default_pc7 l0 t0 r0 b0 l t r b mask 18
    dsimp only [rectCopyDefLocs, rectHeap, rectObj] at htail ⊢
    rw [htail]; simp only [rl, rt, rr, rb, h1m]; rfl

theorem rect_equals_sameRef_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 15 Rect_equals_prog
        (rectInitState [(0, .heapRef 0), (1, .heapRef 0)] (rectHeap l t r b)) =
        some (.i32 1, endSt) := by
  jvm_prove

theorem rect_equals_null_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 20 Rect_equals_prog
        (rectInitState [(0, .heapRef 0), (1, .null)] (rectHeap l t r b)) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem rect_equals_other_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 20 Rect_equals_prog
        (rectInitState [(0, .heapRef 0), (1, .heapRef 1)] (rectAndObjHeap l t r b)) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem rect_equals_rect_equiv (l1 t1 r1 b1 l2 t2 r2 b2 : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 60 Rect_equals_prog
        (rectInitState [(0, .heapRef 0), (1, .heapRef 1)]
          (rectTwoHeap l1 t1 r1 b1 l2 t2 r2 b2)) =
        some (.i32 (if rectEqualsFields l1 t1 r1 b1 l2 t2 r2 b2 then 1 else 0), endSt) := by
  apply rect_exists_of_fast_fst rfl
  unfold rectEqualsFields
  dsimp only [rectInitState, Jvm.initJvmState, List.foldl, rectTwoHeap, rectObj]
  jvm_auto_step; dsimp only
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((rectFloatCompare l1 l2 == 0)))) (fun hl => ?_) (fun hl => ?_)
  · simp only [hl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := rectHooks) (h := hl)]
    jvm_auto_step
  · simp only [hl, Bool.true_and]
    rw [Jvm.runJvmResFast_ifeq_branch (hooks := rectHooks) (h := beq_iff_eq.mp hl)]
    dsimp only [Rect_equals_prog, List.drop]
    jvm_auto_step; dsimp only
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((rectFloatCompare t1 t2 == 0)))) (fun ht => ?_) (fun ht => ?_)
    · simp only [ht, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := rectHooks) (h := ht)]
      jvm_auto_step
    · simp only [ht, Bool.true_and]
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := rectHooks) (h := beq_iff_eq.mp ht)]
      dsimp only [Rect_equals_prog, List.drop]
      jvm_auto_step; dsimp only
      refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((rectFloatCompare r1 r2 == 0)))) (fun hr => ?_) (fun hr => ?_)
      · simp only [hr, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := rectHooks) (h := hr)]
        jvm_auto_step
      · simp only [hr, Bool.true_and]
        rw [Jvm.runJvmResFast_ifeq_branch (hooks := rectHooks) (h := beq_iff_eq.mp hr)]
        dsimp only [Rect_equals_prog, List.drop]
        jvm_auto_step; dsimp only
        refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((rectFloatCompare b1 b2 == 0)))) (fun hb => ?_) (fun hb => ?_)
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := rectHooks) (h := hb)]
          jvm_auto_step
        · simp only [hb, ↓reduceIte]
          rw [Jvm.runJvmResFast_ifeq_branch (hooks := rectHooks) (h := beq_iff_eq.mp hb)]
          dsimp only [Rect_equals_prog, List.drop]
          jvm_auto_step

theorem rect_hashCode_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 35 Rect_hashCode_prog
        (rectInitState [(0, .heapRef 0)] (rectHeap l t r b)) =
        some (.i32 (rectHashCode l t r b), endSt) := by
  unfold rectHashCode
  jvm_prove

theorem rect_access_getZero_cp_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 10 Rect_access_getZero_cp_prog
        (rectInitState [] (rectZeroStaticHeap l t r b)) =
        some (.heapRef 0, endSt) ∧
      rectReadFields? endSt.jvmHeap (.heapRef 0) = some (l, t, r, b) := by
  jvm_prove

theorem rect_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rectHooks 25 Rect_clinit_prog (rectInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/geometry/Rect" "Companion" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "androidx/compose/ui/geometry/Rect$Companion" []) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/geometry/Rect" "Zero" =
        some (.heapRef 1) ∧
      rectReadFields? endSt.jvmHeap (.heapRef 1) =
        some (Float32.ofBits 0, Float32.ofBits 0, Float32.ofBits 0, Float32.ofBits 0) := by
  jvm_prove

end ExternalDeps.KotlinJvmVerification

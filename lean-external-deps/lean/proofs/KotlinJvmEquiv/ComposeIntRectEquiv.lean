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

/-!
# Compose `IntRect` JVM Bytecode Equivalence

Proves symbolic JVM bytecode equivalence for all 46 lifted methods of
`androidx/compose/ui/unit/IntRect`.
-/

/-- Initial JVM state helper for `IntRect` bytecode verification. -/
def intRectInitState (slots : List (Nat × JvmVal Unit))
    (jvmHeap : JvmHeap Unit := {}) : JvmState Unit Unit :=
  initJvmState slots (.i32 0) () jvmHeap

/-- Heap containing a single `androidx/compose/ui/unit/IntRect` instance at address `0`. -/
def intRectHeap (left top right bottom : UInt32) : JvmHeap Unit :=
  { objects := #[.instance "androidx/compose/ui/unit/IntRect" [
      ("left", .i32 left),
      ("top", .i32 top),
      ("right", .i32 right),
      ("bottom", .i32 bottom)]] }

/-- Heap containing two `androidx/compose/ui/unit/IntRect` instances at addresses `0` and `1`. -/
def intRectTwoHeap (l1 t1 r1 b1 l2 t2 r2 b2 : UInt32) : JvmHeap Unit :=
  { objects := #[
      .instance "androidx/compose/ui/unit/IntRect" [
        ("left", .i32 l1),
        ("top", .i32 t1),
        ("right", .i32 r1),
        ("bottom", .i32 b1)],
      .instance "androidx/compose/ui/unit/IntRect" [
        ("left", .i32 l2),
        ("top", .i32 t2),
        ("right", .i32 r2),
        ("bottom", .i32 b2)]] }

/-- Signed 32-bit absolute value matching `java.lang.Math.abs(int)`. -/
def intRectI32Abs (x : UInt32) : UInt32 :=
  if x.toBitVec.slt 0#32 then -x else x

/-- Signed 32-bit minimum matching `java.lang.Math.min(int, int)`. -/
def intRectI32Min (a b : UInt32) : UInt32 :=
  if a.toBitVec.slt b.toBitVec then a else b

/-- Signed 32-bit maximum matching `java.lang.Math.max(int, int)`. -/
def intRectI32Max (a b : UInt32) : UInt32 :=
  if a.toBitVec.slt b.toBitVec then b else a

/-- Signed 32-bit truncating division by `2` matching JVM `idiv` by `2`. -/
def intRectI32Div2 (x : UInt32) : UInt32 :=
  UInt32.ofBitVec (x.toBitVec.sdiv (2 : UInt32).toBitVec)

/-- Mathematical specification of `IntRect.isEmpty`. -/
def intRectIsEmpty (left top right bottom : UInt32) : Bool :=
  right.toBitVec.sle left.toBitVec || bottom.toBitVec.sle top.toBitVec

/-- Mathematical specification of `IntRect.overlaps`. -/
def intRectOverlaps (l1 t1 r1 b1 l2 t2 r2 b2 : UInt32) : Bool :=
  l2.toBitVec.slt r1.toBitVec && l1.toBitVec.slt r2.toBitVec &&
    t2.toBitVec.slt b1.toBitVec && t1.toBitVec.slt b2.toBitVec

/-- Mathematical specification of `IntRect.contains(IntOffset)`. -/
def intRectContains (left top right bottom : UInt32) (offset : UInt64) : Bool :=
  let x := ComposeLife.ExternalDeps.Model.unpackHighI32 offset
  let y := ComposeLife.ExternalDeps.Model.unpackLowI32 offset
  left.toBitVec.sle x.toBitVec && x.toBitVec.slt right.toBitVec &&
    top.toBitVec.sle y.toBitVec && y.toBitVec.slt bottom.toBitVec

/-- Mathematical specification of `IntRect.hashCode`. -/
def intRectHashCode (left top right bottom : UInt32) : UInt32 :=
  ((left * 31 + top) * 31 + right) * 31 + bottom

/-- Mathematical specification of `IntRect.toString`. -/
def intRectToString (left top right bottom : UInt32) : String :=
  "IntRect.fromLTRB(" ++ i32ToDecimalString left ++ ", " ++
    i32ToDecimalString top ++ ", " ++
    i32ToDecimalString right ++ ", " ++
    i32ToDecimalString bottom ++ ")"

private def intRectIsInstance (h : JvmHeap Unit) (cls : String) (v : JvmVal Unit) : Bool :=
  match v with
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance objCls _) => objCls == cls
    | _ => false
  | _ => false

private def intRectReadI32Field (h : JvmHeap Unit) (v : JvmVal Unit) (field : String) :
    Option UInt32 :=
  match v with
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance "androidx/compose/ui/unit/IntRect" fields) =>
      match (fields.find? (fun (f, _) => f == field)).map Prod.snd with
      | some (.i32 x) => some x
      | _ => none
    | _ => none
  | _ => none

/-- Self-contained JVM hooks for `androidx/compose/ui/unit/IntRect`. -/
def intRectHooks : JvmHooks Unit Unit where
  beqExt := fun _ _ => true
  stepNewClass st cls :=
    match cls with
    | "androidx/compose/ui/unit/IntRect" =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance cls [
          ("left", .i32 0),
          ("top", .i32 0),
          ("right", .i32 0),
          ("bottom", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/unit/IntRect$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ => .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/ui/unit/IntRect", "<init>", "(IIII)V",
        b :: r :: t :: l :: .heapRef addr :: rest =>
      match l.asI32?, t.asI32?, r.asI32?, b.asI32? with
      | some vl, some vt, some vr, some vb =>
        if intRectIsInstance st.jvmHeap "androidx/compose/ui/unit/IntRect" (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr
            (.instance "androidx/compose/ui/unit/IntRect" [
              ("left", .i32 vl),
              ("top", .i32 vt),
              ("right", .i32 vr),
              ("bottom", .i32 vb)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _, _, _ => .inr none
    | "androidx/compose/ui/unit/IntRect$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef addr :: rest =>
      if intRectIsInstance st.jvmHeap "androidx/compose/ui/unit/IntRect$Companion" (.heapRef addr) then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/unit/IntRect", "getWidth", "()I", recv :: rest =>
      match intRectReadI32Field st.jvmHeap recv "right",
            intRectReadI32Field st.jvmHeap recv "left" with
      | some r, some l => .inl (some { st with pc := st.pc + 1, stack := .i32 (r - l) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/unit/IntRect", "getHeight", "()I", recv :: rest =>
      match intRectReadI32Field st.jvmHeap recv "bottom",
            intRectReadI32Field st.jvmHeap recv "top" with
      | some b, some t => .inl (some { st with pc := st.pc + 1, stack := .i32 (b - t) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/unit/IntRect", "inflate", "(I)Landroidx/compose/ui/unit/IntRect;",
        delta :: recv :: rest =>
      match delta.asI32?,
            intRectReadI32Field st.jvmHeap recv "left",
            intRectReadI32Field st.jvmHeap recv "top",
            intRectReadI32Field st.jvmHeap recv "right",
            intRectReadI32Field st.jvmHeap recv "bottom" with
      | some d, some l, some t, some r, some b =>
        let (addr, h') := st.jvmHeap.allocFast
          (.instance "androidx/compose/ui/unit/IntRect" [
            ("left", .i32 (l - d)),
            ("top", .i32 (t - d)),
            ("right", .i32 (r + d)),
            ("bottom", .i32 (b + d))])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _, _, _, _ => .inr none
    | "androidx/compose/ui/unit/IntRect", "copy", "(IIII)Landroidx/compose/ui/unit/IntRect;",
        b :: r :: t :: l :: recv :: rest =>
      match l.asI32?, t.asI32?, r.asI32?, b.asI32? with
      | some vl, some vt, some vr, some vb =>
        if intRectIsInstance st.jvmHeap "androidx/compose/ui/unit/IntRect" recv then
          let (addr, h') := st.jvmHeap.allocFast
            (.instance "androidx/compose/ui/unit/IntRect" [
              ("left", .i32 vl),
              ("top", .i32 vt),
              ("right", .i32 vr),
              ("bottom", .i32 vb)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        else .inr none
      | _, _, _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/unit/IntOffset", "getX-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (ComposeLife.ExternalDeps.Model.unpackHighI32 p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "getY-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (ComposeLife.ExternalDeps.Model.unpackLowI32 p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "constructor-impl", "(J)J", .i64 p :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
    | "androidx/compose/ui/unit/IntSize", "constructor-impl", "(J)J", .i64 p :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
    | "java/lang/Integer", "hashCode", "(I)I", v :: rest =>
      match v.asI32? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest })
      | none => .inr none
    | "java/lang/Math", "min", "(II)I", b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (intRectI32Min va vb) :: rest })
      | _, _ => .inr none
    | _, _, _, _ => .inr none

private instance : HasDefaultIsZero intRectHooks := ⟨rfl⟩

/-! ### Bit-level, Comparison, Branch, and String-Concat Helper Lemmas -/

private theorem intRect_signExtend_u32_shl32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64 =
      a.toUInt64 <<< 32 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 : (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<<
      ((32 : UInt32) &&& 63).toUInt64).toBitVec =
      BitVec.signExtend 64 a.toBitVec <<< (32 : Nat) := rfl
  have h2 : (a.toUInt64 <<< 32).toBitVec = BitVec.setWidth 64 a.toBitVec <<< (32 : Nat) := rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp [BitVec.getElem_shiftLeft, hlt]
  · have hlt2 : i - 32 < 32 := by omega
    simp [BitVec.getElem_shiftLeft, BitVec.getElem_signExtend, BitVec.getElem_setWidth, hlt, hlt2]

private theorem intRect_u32_toUInt64_and_mask (a : UInt32) :
    a.toUInt64 &&& 0xFFFFFFFF = a.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 : (a.toUInt64 &&& 0xFFFFFFFF).toBitVec =
      BitVec.setWidth 64 a.toBitVec &&& BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
  have h2 : a.toUInt64.toBitVec = BitVec.setWidth 64 a.toBitVec := rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp only [BitVec.getElem_and, BitVec.getElem_setWidth,
      BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_allOnes, Bool.and_true]
  · have hge : 32 ≤ i := Nat.le_of_not_lt hlt
    simp only [BitVec.getElem_and, BitVec.getElem_setWidth,
      BitVec.getLsbD_allOnes, hlt, decide_false, Bool.and_false]
    exact (BitVec.getLsbD_of_ge a.toBitVec i hge).symm

private theorem intRect_pack_raw (hi lo : UInt32) :
    (UInt64.ofBitVec (BitVec.signExtend 64 hi.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      lo.toUInt64 =
    ComposeLife.ExternalDeps.Model.packIntPair hi lo := by
  unfold ComposeLife.ExternalDeps.Model.packIntPair
  rw [intRect_signExtend_u32_shl32, intRect_u32_toUInt64_and_mask]

private theorem intRect_not_slt_eq_sle (a b : UInt32) :
    (!(a.toBitVec.slt b.toBitVec)) = b.toBitVec.sle a.toBitVec := by
  simp only [BitVec.slt, BitVec.sle]
  by_cases h : a.toBitVec.toInt < b.toBitVec.toInt
  · have h2 : ¬(b.toBitVec.toInt ≤ a.toBitVec.toInt) := by omega
    simp [h, h2]
  · have h2 : b.toBitVec.toInt ≤ a.toBitVec.toInt := by omega
    simp [h, h2]

private theorem intRect_not_sle_eq_slt (a b : UInt32) :
    (!(a.toBitVec.sle b.toBitVec)) = b.toBitVec.slt a.toBitVec := by
  simp only [BitVec.slt, BitVec.sle]
  by_cases h : a.toBitVec.toInt ≤ b.toBitVec.toInt
  · have h2 : ¬(b.toBitVec.toInt < a.toBitVec.toInt) := by omega
    simp [h, h2]
  · have h2 : b.toBitVec.toInt < a.toBitVec.toInt := by omega
    simp [h, h2]

private theorem intRect_sub_neg (a b : UInt32) : a - -b = a + b := by
  apply UInt32.eq_of_toBitVec_eq
  change a.toBitVec - -b.toBitVec = a.toBitVec + b.toBitVec
  bv_omega

private theorem intRect_add_neg (a b : UInt32) : a + -b = a - b := by
  apply UInt32.eq_of_toBitVec_eq
  change a.toBitVec + -b.toBitVec = a.toBitVec - b.toBitVec
  bv_omega

private theorem intRect_runJvmResFast_if_icmpge_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List (JvmVal Unit)} {locs : Nat → JvmVal Unit}
    {jh : JvmHeap Unit} (h : b.toBitVec.sle a.toBitVec = true) :
    runJvmResFast intRectHooks (f1 + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      runJvmResFast intRectHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, ()⟩ := by
  rw [runJvmResFast_at_branch_cons intRectHooks (hbr := rfl)]
  simp [evalResBranchInstrCons, isBranchInstr, dispatchBranch, h]

private theorem intRect_runJvmResFast_if_icmpge_fallthrough {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List (JvmVal Unit)} {locs : Nat → JvmVal Unit}
    {jh : JvmHeap Unit} (h : b.toBitVec.sle a.toBitVec = false) :
    runJvmResFast intRectHooks (f1 + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      runJvmResFast intRectHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, ()⟩ := by
  rw [runJvmResFast_at_branch_cons intRectHooks (hbr := rfl)]
  simp [evalResBranchInstrCons, isBranchInstr, dispatchBranch, h]

private theorem intRect_runJvmResFast_if_icmple_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List (JvmVal Unit)} {locs : Nat → JvmVal Unit}
    {jh : JvmHeap Unit} (h : a.toBitVec.sle b.toBitVec = true) :
    runJvmResFast intRectHooks (f1 + 1) prog pc (.if_icmple target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      runJvmResFast intRectHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, ()⟩ := by
  rw [runJvmResFast_at_branch_cons intRectHooks (hbr := rfl)]
  simp [evalResBranchInstrCons, isBranchInstr, dispatchBranch, h]

private theorem intRect_runJvmResFast_if_icmple_fallthrough {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List (JvmVal Unit)} {locs : Nat → JvmVal Unit}
    {jh : JvmHeap Unit} (h : a.toBitVec.sle b.toBitVec = false) :
    runJvmResFast intRectHooks (f1 + 1) prog pc (.if_icmple target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      runJvmResFast intRectHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, ()⟩ := by
  rw [runJvmResFast_at_branch_cons intRectHooks (hbr := rfl)]
  simp [evalResBranchInstrCons, isBranchInstr, dispatchBranch, h]

private theorem intRect_runJvmResFast_if_icmpgt_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List (JvmVal Unit)} {locs : Nat → JvmVal Unit}
    {jh : JvmHeap Unit} (h : b.toBitVec.slt a.toBitVec = true) :
    runJvmResFast intRectHooks (f1 + 1) prog pc (.if_icmpgt target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      runJvmResFast intRectHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, ()⟩ := by
  rw [runJvmResFast_at_branch_cons intRectHooks (hbr := rfl)]
  simp [evalResBranchInstrCons, isBranchInstr, dispatchBranch, h]

private theorem intRect_runJvmResFast_if_icmpgt_fallthrough {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List (JvmVal Unit)} {locs : Nat → JvmVal Unit}
    {jh : JvmHeap Unit} (h : b.toBitVec.slt a.toBitVec = false) :
    runJvmResFast intRectHooks (f1 + 1) prog pc (.if_icmpgt target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      runJvmResFast intRectHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, ()⟩ := by
  rw [runJvmResFast_at_branch_cons intRectHooks (hbr := rfl)]
  simp [evalResBranchInstrCons, isBranchInstr, dispatchBranch, h]

private theorem intRect_evalConcat_toString (l t r b : UInt32) :
    evalMakeConcatWithConstants (Ext := Unit)
      "IntRect.fromLTRB(\x01, \x01, \x01, \x01)" "(IIII)Ljava/lang/String;"
      [.i32 b, .i32 r, .i32 t, .i32 l] (fun _ => none) =
      some (intRectToString l t r b, []) := by
  have hlist : "IntRect.fromLTRB(\x01, \x01, \x01, \x01)".toList =
      ['I', 'n', 't', 'R', 'e', 'c', 't', '.', 'f', 'r', 'o', 'm', 'L', 'T', 'R', 'B', '(',
        Char.ofNat 1, ',', ' ', Char.ofNat 1, ',', ' ', Char.ofNat 1, ',', ' ', Char.ofNat 1, ')'] := by
    decide
  have htags : parseMethodParamTags "(IIII)Ljava/lang/String;" = ['I', 'I', 'I', 'I'] := by decide
  unfold evalMakeConcatWithConstants intRectToString
  rw [htags, hlist]
  change some
    ("I" ++ ("n" ++ ("t" ++ ("R" ++ ("e" ++ ("c" ++ ("t" ++ ("." ++
      ("f" ++ ("r" ++ ("o" ++ ("m" ++ ("L" ++ ("T" ++ ("R" ++ ("B" ++ ("(" ++
      (i32ToDecimalString l ++ ("," ++ (" " ++ (i32ToDecimalString t ++
      ("," ++ (" " ++ (i32ToDecimalString r ++ ("," ++ (" " ++
      (i32ToDecimalString b ++ (")" ++ ""))))))))))))))))))))))))))), []) = _
  have hpre :
      "I" ++ "n" ++ "t" ++ "R" ++ "e" ++ "c" ++ "t" ++ "." ++
      "f" ++ "r" ++ "o" ++ "m" ++ "L" ++ "T" ++ "R" ++ "B" ++ "(" = "IntRect.fromLTRB(" := rfl
  have hcs : "," ++ " " = ", " := rfl
  simp only [String.append_empty, ← String.append_assoc, hpre, hcs]

private theorem intRect_runJvmResFast_concatToString {f pc : Nat} {prog rest : List JvmInstr}
    {l t r b : UInt32} {locs : Nat → JvmVal Unit} {jh : JvmHeap Unit} :
    runJvmResFast intRectHooks (f + 1) prog pc
        (.invokedynamic "makeConcatWithConstants"
          "IntRect.fromLTRB(\x01, \x01, \x01, \x01)" "(IIII)Ljava/lang/String;" :: rest)
        ⟨pc, [.i32 b, .i32 r, .i32 t, .i32 l], locs, jh, ()⟩ =
      runJvmResFast intRectHooks f prog (pc + 1) rest
        ⟨pc + 1, [.str (intRectToString l t r b)], locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr intRectHooks rfl (by simp)
    (by
      change (match evalMakeConcatWithConstants (Ext := Unit)
          "IntRect.fromLTRB(\x01, \x01, \x01, \x01)" "(IIII)Ljava/lang/String;"
          [.i32 b, .i32 r, .i32 t, .i32 l] (fun _ => none) with
        | some (s, stk') => Sum.inl (some (JvmState.mk (pc + 1) (.str s :: stk') locs jh ()))
        | none => Sum.inr none) = _
      rw [intRect_evalConcat_toString]) rfl

/-! ### Constructor, Field Accessors, Annotations, and Dimensions (1–17) -/

/-- 1/46: `IntRect.<init>(IIII)V` initializes `Object` and writes `left`, `top`, `right`, `bottom`. -/
theorem intRect_init_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 25 IntRect_init_prog
        (intRectInitState [(0, .heapRef 0), (1, .i32 left), (2, .i32 top),
          (3, .i32 right), (4, .i32 bottom)] (intRectHeap 0 0 0 0)) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "left" = some (.i32 left) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "top" = some (.i32 top) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "right" = some (.i32 right) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "bottom" = some (.i32 bottom) := by
  jvm_prove

/-- 2/46: `IntRect.getLeft()I` reads the `left` field. -/
theorem intRect_getLeft_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 10 IntRect_getLeft_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i32 left, endSt) := by
  jvm_prove

/-- 3/46: `IntRect.getLeft$annotations()V` is an empty annotation holder returning `Unit`. -/
theorem intRect_getLeft_annotations_equiv :
    ∃ endSt,
      runJvmRes intRectHooks 5 IntRect_getLeft_annotations_prog
        (intRectInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 4/46: `IntRect.getTop()I` reads the `top` field. -/
theorem intRect_getTop_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 10 IntRect_getTop_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i32 top, endSt) := by
  jvm_prove

/-- 5/46: `IntRect.getTop$annotations()V` is an empty annotation holder returning `Unit`. -/
theorem intRect_getTop_annotations_equiv :
    ∃ endSt,
      runJvmRes intRectHooks 5 IntRect_getTop_annotations_prog
        (intRectInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 6/46: `IntRect.getRight()I` reads the `right` field. -/
theorem intRect_getRight_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 10 IntRect_getRight_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i32 right, endSt) := by
  jvm_prove

/-- 7/46: `IntRect.getRight$annotations()V` is an empty annotation holder returning `Unit`. -/
theorem intRect_getRight_annotations_equiv :
    ∃ endSt,
      runJvmRes intRectHooks 5 IntRect_getRight_annotations_prog
        (intRectInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 8/46: `IntRect.getBottom()I` reads the `bottom` field. -/
theorem intRect_getBottom_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 10 IntRect_getBottom_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i32 bottom, endSt) := by
  jvm_prove

/-- 9/46: `IntRect.getBottom$annotations()V` is an empty annotation holder returning `Unit`. -/
theorem intRect_getBottom_annotations_equiv :
    ∃ endSt,
      runJvmRes intRectHooks 5 IntRect_getBottom_annotations_prog
        (intRectInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 10/46: `IntRect.getWidth()I` computes `right - left` modulo `2^32`. -/
theorem intRect_getWidth_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 15 IntRect_getWidth_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i32 (right - left), endSt) := by
  jvm_prove

/-- 11/46: `IntRect.getWidth$annotations()V` is an empty annotation holder returning `Unit`. -/
theorem intRect_getWidth_annotations_equiv :
    ∃ endSt,
      runJvmRes intRectHooks 5 IntRect_getWidth_annotations_prog
        (intRectInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 12/46: `IntRect.getHeight()I` computes `bottom - top` modulo `2^32`. -/
theorem intRect_getHeight_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 15 IntRect_getHeight_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i32 (bottom - top), endSt) := by
  jvm_prove

/-- 13/46: `IntRect.getHeight$annotations()V` is an empty annotation holder returning `Unit`. -/
theorem intRect_getHeight_annotations_equiv :
    ∃ endSt,
      runJvmRes intRectHooks 5 IntRect_getHeight_annotations_prog
        (intRectInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 14/46: `IntRect.getSize-YbymL2g()J` packs `(right - left, bottom - top)` as `IntSize`. -/
theorem intRect_getSize_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 40 IntRect_getSize_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packIntPair (right - left) (bottom - top)), endSt) := by
  rw [← intRect_pack_raw]
  jvm_prove

/-- 15/46: `IntRect.getSize-YbymL2g$annotations()V` is an empty annotation holder returning `Unit`. -/
theorem intRect_getSize_YbymL2g_annotations_equiv :
    ∃ endSt,
      runJvmRes intRectHooks 5 IntRect_getSize_YbymL2g_annotations_prog
        (intRectInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 16/46: `IntRect.isEmpty()Z` returns `1` iff `right ≤ left ∨ bottom ≤ top` (signed 32-bit). -/
theorem intRect_isEmpty_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 30 IntRect_isEmpty_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i32 (if intRectIsEmpty left top right bottom then 1 else 0), endSt) := by
  unfold intRectIsEmpty
  cases hlr : right.toBitVec.sle left.toBitVec
  · cases htb : top.toBitVec.slt bottom.toBitVec
    · have hbt : bottom.toBitVec.sle top.toBitVec = true := by
        rw [← intRect_not_slt_eq_sle, htb]; rfl
      simp only [hbt, Bool.false_or, ↓reduceIte]
      jvm_to_fast
      dsimp only [intRectInitState, initJvmState, intRectHeap]
      jvm_auto_step
      rw [intRect_runJvmResFast_if_icmpge_fallthrough hlr]
      jvm_auto_step
      rw [runJvmResFast_if_icmplt_fallthrough intRectHooks htb]
      jvm_auto_step
    · have hbt : bottom.toBitVec.sle top.toBitVec = false := by
        rw [← intRect_not_slt_eq_sle, htb]; rfl
      simp only [hbt, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      jvm_to_fast
      dsimp only [intRectInitState, initJvmState, intRectHeap]
      jvm_auto_step
      rw [intRect_runJvmResFast_if_icmpge_fallthrough hlr]
      jvm_auto_step
      rw [runJvmResFast_if_icmplt_branch intRectHooks htb]
      dsimp only [IntRect_isEmpty_prog, List.drop]
      jvm_auto_step
  · simp only [Bool.true_or, ↓reduceIte]
    jvm_to_fast
    dsimp only [intRectInitState, initJvmState, intRectHeap]
    jvm_auto_step
    rw [intRect_runJvmResFast_if_icmpge_branch hlr]
    dsimp only [IntRect_isEmpty_prog, List.drop]
    jvm_auto_step

/-- 17/46: `IntRect.isEmpty$annotations()V` is an empty annotation holder returning `Unit`. -/
theorem intRect_isEmpty_annotations_equiv :
    ∃ endSt,
      runJvmRes intRectHooks 5 IntRect_isEmpty_annotations_prog
        (intRectInitState []) = some (.unit, endSt) := by
  jvm_prove

/-! ### Geometric Transformations & Relations (18–25) -/

/-- 18/46: `IntRect.translate--gyyYBs(J)Landroidx/compose/ui/unit/IntRect;` shifts all four bounds
by the unpacked `(x, y)` components of `offset`. -/
theorem intRect_translate_equiv (left top right bottom : UInt32) (offset : UInt64) :
    let dx := ComposeLife.ExternalDeps.Model.unpackHighI32 offset
    let dy := ComposeLife.ExternalDeps.Model.unpackLowI32 offset
    ∃ endSt,
      runJvmRes intRectHooks 40 IntRect_translate_prog
        (intRectInitState [(0, .heapRef 0), (1, .i64 offset)] (intRectHeap left top right bottom)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" = some (.i32 (left + dx)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" = some (.i32 (top + dy)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" = some (.i32 (right + dx)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" = some (.i32 (bottom + dy)) := by
  intro dx dy
  jvm_prove

/-- 19/46: `IntRect.translate(II)Landroidx/compose/ui/unit/IntRect;` shifts all four bounds
by `(translateX, translateY)`. -/
theorem intRect_translate_1_equiv (left top right bottom dx dy : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 35 IntRect_translate_1_prog
        (intRectInitState [(0, .heapRef 0), (1, .i32 dx), (2, .i32 dy)]
          (intRectHeap left top right bottom)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" = some (.i32 (left + dx)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" = some (.i32 (top + dy)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" = some (.i32 (right + dx)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" = some (.i32 (bottom + dy)) := by
  jvm_prove

/-- 20/46: `IntRect.inflate(I)Landroidx/compose/ui/unit/IntRect;` expands edges outward by `delta`. -/
theorem intRect_inflate_equiv (left top right bottom delta : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 35 IntRect_inflate_prog
        (intRectInitState [(0, .heapRef 0), (1, .i32 delta)]
          (intRectHeap left top right bottom)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" = some (.i32 (left - delta)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" = some (.i32 (top - delta)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" = some (.i32 (right + delta)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" = some (.i32 (bottom + delta)) := by
  jvm_prove

/-- 21/46: `IntRect.deflate(I)Landroidx/compose/ui/unit/IntRect;` delegates to `inflate(-delta)`,
contracting edges inward by `delta`. -/
theorem intRect_deflate_equiv (left top right bottom delta : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 15 IntRect_deflate_prog
        (intRectInitState [(0, .heapRef 0), (1, .i32 delta)]
          (intRectHeap left top right bottom)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" = some (.i32 (left + delta)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" = some (.i32 (top + delta)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" = some (.i32 (right - delta)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" = some (.i32 (bottom - delta)) := by
  rw [← intRect_sub_neg left delta, ← intRect_sub_neg top delta,
      ← intRect_add_neg right delta, ← intRect_add_neg bottom delta]
  jvm_prove

/-- 22/46: `IntRect.intersect(Landroidx/compose/ui/unit/IntRect;)Landroidx/compose/ui/unit/IntRect;`
computes `(max(l1, l2), max(t1, t2), min(r1, r2), min(b1, b2))`. -/
theorem intRect_intersect_equiv (l1 t1 r1 b1 l2 t2 r2 b2 : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 40 IntRect_intersect_prog
        (intRectInitState [(0, .heapRef 0), (1, .heapRef 1)]
          (intRectTwoHeap l1 t1 r1 b1 l2 t2 r2 b2)) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "left" = some (.i32 (intRectI32Max l1 l2)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "top" = some (.i32 (intRectI32Max t1 t2)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "right" = some (.i32 (intRectI32Min r1 r2)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "bottom" = some (.i32 (intRectI32Min b1 b2)) := by
  jvm_prove

/-- 23/46: `IntRect.overlaps(Landroidx/compose/ui/unit/IntRect;)Z` returns `1` iff both
horizontal and vertical intervals have non-empty open overlap. -/
theorem intRect_overlaps_equiv (l1 t1 r1 b1 l2 t2 r2 b2 : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 45 IntRect_overlaps_prog
        (intRectInitState [(0, .heapRef 0), (1, .heapRef 1)]
          (intRectTwoHeap l1 t1 r1 b1 l2 t2 r2 b2)) =
        some (.i32 (if intRectOverlaps l1 t1 r1 b1 l2 t2 r2 b2 then 1 else 0), endSt) := by
  unfold intRectOverlaps
  cases h1 : r1.toBitVec.sle l2.toBitVec
  · have h1' : l2.toBitVec.slt r1.toBitVec = true := by
      rw [← intRect_not_sle_eq_slt, h1]; rfl
    cases h2 : l1.toBitVec.slt r2.toBitVec
    · simp only [h1', Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      jvm_to_fast
      dsimp only [intRectInitState, initJvmState, intRectTwoHeap]
      jvm_auto_step
      rw [intRect_runJvmResFast_if_icmple_fallthrough h1]
      jvm_auto_step
      rw [intRect_runJvmResFast_if_icmpgt_fallthrough h2]
      jvm_auto_step
    · cases h3 : b1.toBitVec.sle t2.toBitVec
      · have h3' : t2.toBitVec.slt b1.toBitVec = true := by
          rw [← intRect_not_sle_eq_slt, h3]; rfl
        cases h4 : t1.toBitVec.slt b2.toBitVec
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          jvm_to_fast
          dsimp only [intRectInitState, initJvmState, intRectTwoHeap]
          jvm_auto_step
          rw [intRect_runJvmResFast_if_icmple_fallthrough h1]
          jvm_auto_step
          rw [intRect_runJvmResFast_if_icmpgt_branch h2]
          dsimp only [IntRect_overlaps_prog, List.drop]
          jvm_auto_step
          rw [intRect_runJvmResFast_if_icmple_fallthrough h3]
          jvm_auto_step
          rw [intRect_runJvmResFast_if_icmpgt_fallthrough h4]
          jvm_auto_step
        · simp only [h1', h3', Bool.and_self, ↓reduceIte]
          jvm_to_fast
          dsimp only [intRectInitState, initJvmState, intRectTwoHeap]
          jvm_auto_step
          rw [intRect_runJvmResFast_if_icmple_fallthrough h1]
          jvm_auto_step
          rw [intRect_runJvmResFast_if_icmpgt_branch h2]
          dsimp only [IntRect_overlaps_prog, List.drop]
          jvm_auto_step
          rw [intRect_runJvmResFast_if_icmple_fallthrough h3]
          jvm_auto_step
          rw [intRect_runJvmResFast_if_icmpgt_branch h4]
          dsimp only [IntRect_overlaps_prog, List.drop]
          jvm_auto_step
      · have h3' : t2.toBitVec.slt b1.toBitVec = false := by
          rw [← intRect_not_sle_eq_slt, h3]; rfl
        simp only [h3', Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        jvm_to_fast
        dsimp only [intRectInitState, initJvmState, intRectTwoHeap]
        jvm_auto_step
        rw [intRect_runJvmResFast_if_icmple_fallthrough h1]
        jvm_auto_step
        rw [intRect_runJvmResFast_if_icmpgt_branch h2]
        dsimp only [IntRect_overlaps_prog, List.drop]
        jvm_auto_step
        rw [intRect_runJvmResFast_if_icmple_branch h3]
        dsimp only [IntRect_overlaps_prog, List.drop]
        jvm_auto_step
  · have h1' : l2.toBitVec.slt r1.toBitVec = false := by
      rw [← intRect_not_sle_eq_slt, h1]; rfl
    simp only [h1', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [intRectInitState, initJvmState, intRectTwoHeap]
    jvm_auto_step
    rw [intRect_runJvmResFast_if_icmple_branch h1]
    dsimp only [IntRect_overlaps_prog, List.drop]
    jvm_auto_step

/-- 24/46: `IntRect.getMinDimension()I` computes `min(abs(width), abs(height))`. -/
theorem intRect_getMinDimension_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 20 IntRect_getMinDimension_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i32 (intRectI32Min (intRectI32Abs (right - left)) (intRectI32Abs (bottom - top))), endSt) := by
  jvm_prove

/-- 25/46: `IntRect.getMaxDimension()I` computes `max(abs(width), abs(height))`. -/
theorem intRect_getMaxDimension_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 20 IntRect_getMaxDimension_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i32 (intRectI32Max (intRectI32Abs (right - left)) (intRectI32Abs (bottom - top))), endSt) := by
  jvm_prove

/-! ### Anchor Points (26–34) -/

/-- 26/46: `IntRect.getTopLeft-nOcc-ac()J` packs `(left, top)` as `IntOffset`. -/
theorem intRect_getTopLeft_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 40 IntRect_getTopLeft_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packIntPair left top), endSt) := by
  rw [← intRect_pack_raw]
  jvm_prove

/-- 27/46: `IntRect.getTopCenter-nOcc-ac()J` packs `(left + width / 2, top)` as `IntOffset`. -/
theorem intRect_getTopCenter_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 45 IntRect_getTopCenter_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packIntPair
          (left + intRectI32Div2 (right - left)) top), endSt) := by
  rw [← intRect_pack_raw]
  jvm_prove

/-- 28/46: `IntRect.getTopRight-nOcc-ac()J` packs `(right, top)` as `IntOffset`. -/
theorem intRect_getTopRight_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 40 IntRect_getTopRight_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packIntPair right top), endSt) := by
  rw [← intRect_pack_raw]
  jvm_prove

/-- 29/46: `IntRect.getCenterLeft-nOcc-ac()J` packs `(left, top + height / 2)` as `IntOffset`. -/
theorem intRect_getCenterLeft_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 45 IntRect_getCenterLeft_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packIntPair
          left (top + intRectI32Div2 (bottom - top))), endSt) := by
  rw [← intRect_pack_raw]
  jvm_prove

/-- 30/46: `IntRect.getCenter-nOcc-ac()J` packs `(left + width / 2, top + height / 2)`. -/
theorem intRect_getCenter_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 50 IntRect_getCenter_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packIntPair
          (left + intRectI32Div2 (right - left))
          (top + intRectI32Div2 (bottom - top))), endSt) := by
  rw [← intRect_pack_raw]
  jvm_prove

/-- 31/46: `IntRect.getCenterRight-nOcc-ac()J` packs `(right, top + height / 2)` as `IntOffset`. -/
theorem intRect_getCenterRight_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 45 IntRect_getCenterRight_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packIntPair
          right (top + intRectI32Div2 (bottom - top))), endSt) := by
  rw [← intRect_pack_raw]
  jvm_prove

/-- 32/46: `IntRect.getBottomLeft-nOcc-ac()J` packs `(left, bottom)` as `IntOffset`. -/
theorem intRect_getBottomLeft_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 40 IntRect_getBottomLeft_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packIntPair left bottom), endSt) := by
  rw [← intRect_pack_raw]
  jvm_prove

/-- 33/46: `IntRect.getBottomCenter-nOcc-ac()J` packs `(left + width / 2, bottom)` as `IntOffset`. -/
theorem intRect_getBottomCenter_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 45 IntRect_getBottomCenter_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packIntPair
          (left + intRectI32Div2 (right - left)) bottom), endSt) := by
  rw [← intRect_pack_raw]
  jvm_prove

/-- 34/46: `IntRect.getBottomRight-nOcc-ac()J` packs `(right, bottom)` as `IntOffset`. -/
theorem intRect_getBottomRight_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 40 IntRect_getBottomRight_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i64 (ComposeLife.ExternalDeps.Model.packIntPair right bottom), endSt) := by
  rw [← intRect_pack_raw]
  jvm_prove

/-! ### Membership, Formatting, Data-Class Components, Copy, Hash, Equals, Statics (35–46) -/

/-- 35/46: `IntRect.contains--gyyYBs(J)Z` returns `1` iff `left ≤ x < right ∧ top ≤ y < bottom`. -/
theorem intRect_contains_equiv (left top right bottom : UInt32) (offset : UInt64) :
    ∃ endSt,
      runJvmRes intRectHooks 45 IntRect_contains_prog
        (intRectInitState [(0, .heapRef 0), (1, .i64 offset)]
          (intRectHeap left top right bottom)) =
        some (.i32 (if intRectContains left top right bottom offset then 1 else 0), endSt) := by
  let x := ComposeLife.ExternalDeps.Model.unpackHighI32 offset
  let y := ComposeLife.ExternalDeps.Model.unpackLowI32 offset
  let h0 := intRectHeap left top right bottom
  let st0 := intRectInitState [(0, .heapRef 0), (1, .i64 offset)] h0
  let locs := st0.locals
  have hblk0 :
      runJvmResFast intRectHooks 45 IntRect_contains_prog 0 IntRect_contains_prog st0 =
      runJvmResFast intRectHooks 41 IntRect_contains_prog 4
        (.if_icmplt 22 :: IntRect_contains_prog.drop 5)
        ⟨4, [.i32 left, .i32 x], locs, h0, ()⟩ :=
    runJvmResFast_of_stepFastN intRectHooks 4 45 IntRect_contains_prog 0 IntRect_contains_prog st0
      41 4 (.if_icmplt 22 :: IntRect_contains_prog.drop 5)
      ⟨4, [.i32 left, .i32 x], locs, h0, ()⟩ (by jvm_rfl)
  have hblk1 :
      runJvmResFast intRectHooks 40 IntRect_contains_prog 5 (IntRect_contains_prog.drop 5)
        ⟨5, [], locs, h0, ()⟩ =
      runJvmResFast intRectHooks 36 IntRect_contains_prog 9
        (.if_icmpge 22 :: IntRect_contains_prog.drop 10)
        ⟨9, [.i32 right, .i32 x], locs, h0, ()⟩ :=
    runJvmResFast_of_stepFastN intRectHooks 4 40 IntRect_contains_prog 5 (IntRect_contains_prog.drop 5)
      ⟨5, [], locs, h0, ()⟩
      36 9 (.if_icmpge 22 :: IntRect_contains_prog.drop 10)
      ⟨9, [.i32 right, .i32 x], locs, h0, ()⟩ (by jvm_rfl)
  have hblk2 :
      runJvmResFast intRectHooks 35 IntRect_contains_prog 10 (IntRect_contains_prog.drop 10)
        ⟨10, [], locs, h0, ()⟩ =
      runJvmResFast intRectHooks 31 IntRect_contains_prog 14
        (.if_icmplt 22 :: IntRect_contains_prog.drop 15)
        ⟨14, [.i32 top, .i32 y], locs, h0, ()⟩ :=
    runJvmResFast_of_stepFastN intRectHooks 4 35 IntRect_contains_prog 10 (IntRect_contains_prog.drop 10)
      ⟨10, [], locs, h0, ()⟩
      31 14 (.if_icmplt 22 :: IntRect_contains_prog.drop 15)
      ⟨14, [.i32 top, .i32 y], locs, h0, ()⟩ (by jvm_rfl)
  have hblk3 :
      runJvmResFast intRectHooks 30 IntRect_contains_prog 15 (IntRect_contains_prog.drop 15)
        ⟨15, [], locs, h0, ()⟩ =
      runJvmResFast intRectHooks 26 IntRect_contains_prog 19
        (.if_icmpge 22 :: IntRect_contains_prog.drop 20)
        ⟨19, [.i32 bottom, .i32 y], locs, h0, ()⟩ :=
    runJvmResFast_of_stepFastN intRectHooks 4 30 IntRect_contains_prog 15 (IntRect_contains_prog.drop 15)
      ⟨15, [], locs, h0, ()⟩
      26 19 (.if_icmpge 22 :: IntRect_contains_prog.drop 20)
      ⟨19, [.i32 bottom, .i32 y], locs, h0, ()⟩ (by jvm_rfl)
  have hret0 : ∀ f,
      runJvmResFast intRectHooks (f + 2) IntRect_contains_prog 22 (IntRect_contains_prog.drop 22)
        ⟨22, [], locs, h0, ()⟩ = some (.i32 0, ⟨23, [.i32 0], locs, h0, ()⟩) :=
    fun _ => rfl
  have hret1 :
      runJvmResFast intRectHooks 25 IntRect_contains_prog 20 (IntRect_contains_prog.drop 20)
        ⟨20, [], locs, h0, ()⟩ = some (.i32 1, ⟨23, [.i32 1], locs, h0, ()⟩) := by jvm_rfl
  unfold intRectContains
  change ∃ endSt,
    runJvmRes intRectHooks 45 IntRect_contains_prog st0 =
      some (.i32 (if left.toBitVec.sle x.toBitVec && x.toBitVec.slt right.toBitVec &&
          top.toBitVec.sle y.toBitVec && y.toBitVec.slt bottom.toBitVec then 1 else 0), endSt)
  cases h1 : x.toBitVec.slt left.toBitVec
  · have h1' : left.toBitVec.sle x.toBitVec = true := by
      rw [← intRect_not_slt_eq_sle, h1]; rfl
    cases h2 : right.toBitVec.sle x.toBitVec
    · have h2' : x.toBitVec.slt right.toBitVec = true := by
        rw [← intRect_not_sle_eq_slt, h2]; rfl
      cases h3 : y.toBitVec.slt top.toBitVec
      · have h3' : top.toBitVec.sle y.toBitVec = true := by
          rw [← intRect_not_slt_eq_sle, h3]; rfl
        cases h4 : bottom.toBitVec.sle y.toBitVec
        · have h4' : y.toBitVec.slt bottom.toBitVec = true := by
            rw [← intRect_not_sle_eq_slt, h4]; rfl
          simp only [h1', h2', h3', h4', Bool.and_self, ↓reduceIte]
          refine ⟨⟨23, [.i32 1], locs, h0, ()⟩,
            runJvmRes_of_runJvmResFast0 intRectHooks 45 IntRect_contains_prog st0 _ rfl ?_⟩
          rw [hblk0, runJvmResFast_if_icmplt_fallthrough intRectHooks h1,
              hblk1, intRect_runJvmResFast_if_icmpge_fallthrough h2,
              hblk2, runJvmResFast_if_icmplt_fallthrough intRectHooks h3,
              hblk3, intRect_runJvmResFast_if_icmpge_fallthrough h4, hret1]
        · have h4' : y.toBitVec.slt bottom.toBitVec = false := by
            rw [← intRect_not_sle_eq_slt, h4]; rfl
          simp only [h4', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨23, [.i32 0], locs, h0, ()⟩,
            runJvmRes_of_runJvmResFast0 intRectHooks 45 IntRect_contains_prog st0 _ rfl ?_⟩
          rw [hblk0, runJvmResFast_if_icmplt_fallthrough intRectHooks h1,
              hblk1, intRect_runJvmResFast_if_icmpge_fallthrough h2,
              hblk2, runJvmResFast_if_icmplt_fallthrough intRectHooks h3,
              hblk3, intRect_runJvmResFast_if_icmpge_branch h4, hret0 23]
      · have h3' : top.toBitVec.sle y.toBitVec = false := by
          rw [← intRect_not_slt_eq_sle, h3]; rfl
        simp only [h3', Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨23, [.i32 0], locs, h0, ()⟩,
          runJvmRes_of_runJvmResFast0 intRectHooks 45 IntRect_contains_prog st0 _ rfl ?_⟩
        rw [hblk0, runJvmResFast_if_icmplt_fallthrough intRectHooks h1,
            hblk1, intRect_runJvmResFast_if_icmpge_fallthrough h2,
            hblk2, runJvmResFast_if_icmplt_branch intRectHooks h3, hret0 28]
    · have h2' : x.toBitVec.slt right.toBitVec = false := by
        rw [← intRect_not_sle_eq_slt, h2]; rfl
      simp only [h2', Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨23, [.i32 0], locs, h0, ()⟩,
        runJvmRes_of_runJvmResFast0 intRectHooks 45 IntRect_contains_prog st0 _ rfl ?_⟩
      rw [hblk0, runJvmResFast_if_icmplt_fallthrough intRectHooks h1,
          hblk1, intRect_runJvmResFast_if_icmpge_branch h2, hret0 33]
  · have h1' : left.toBitVec.sle x.toBitVec = false := by
      rw [← intRect_not_slt_eq_sle, h1]; rfl
    simp only [h1', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨23, [.i32 0], locs, h0, ()⟩,
      runJvmRes_of_runJvmResFast0 intRectHooks 45 IntRect_contains_prog st0 _ rfl ?_⟩
    rw [hblk0, runJvmResFast_if_icmplt_branch intRectHooks h1, hret0 38]

/-- 36/46: `IntRect.toString()Ljava/lang/String;` formats `"IntRect.fromLTRB(l, t, r, b)"`. -/
theorem intRect_toString_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 20 IntRect_toString_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.str (intRectToString left top right bottom), endSt) := by
  let h0 := intRectHeap left top right bottom
  let loc0 : Nat → JvmVal Unit :=
    List.foldl (fun loc x => setLocal loc x.1 x.2) (fun _ => .i32 0) [(0, .heapRef 0)]
  let outStr := intRectToString left top right bottom
  let endSt : JvmState Unit Unit := ⟨9, [.str outStr], loc0, h0, ()⟩
  have hstep1 :
      runJvmResFast intRectHooks 20 IntRect_toString_prog 0 IntRect_toString_prog
        (intRectInitState [(0, .heapRef 0)] h0) =
      runJvmResFast intRectHooks 12 IntRect_toString_prog 8
        (.invokedynamic "makeConcatWithConstants"
          "IntRect.fromLTRB(\x01, \x01, \x01, \x01)" "(IIII)Ljava/lang/String;" ::
          IntRect_toString_prog.drop 9)
        ⟨8, [.i32 bottom, .i32 right, .i32 top, .i32 left], loc0, h0, ()⟩ :=
    runJvmResFast_of_stepFastN intRectHooks 8 20 IntRect_toString_prog 0 IntRect_toString_prog
      (intRectInitState [(0, .heapRef 0)] h0)
      12 8
      (.invokedynamic "makeConcatWithConstants"
        "IntRect.fromLTRB(\x01, \x01, \x01, \x01)" "(IIII)Ljava/lang/String;" ::
        IntRect_toString_prog.drop 9)
      ⟨8, [.i32 bottom, .i32 right, .i32 top, .i32 left], loc0, h0, ()⟩ (by jvm_rfl)
  have hstep2 :
      runJvmResFast intRectHooks 11 IntRect_toString_prog (8 + 1) (IntRect_toString_prog.drop 9)
        ⟨8 + 1, [.str outStr], loc0, h0, ()⟩ = some (.str outStr, endSt) := by jvm_rfl
  refine ⟨endSt, runJvmRes_of_runJvmResFast0 intRectHooks 20 IntRect_toString_prog
    (intRectInitState [(0, .heapRef 0)] h0) _ rfl ?_⟩
  rw [hstep1, intRect_runJvmResFast_concatToString, hstep2]

/-- 37/46: `IntRect.component1()I` returns `left`. -/
theorem intRect_component1_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 10 IntRect_component1_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i32 left, endSt) := by
  jvm_prove

/-- 38/46: `IntRect.component2()I` returns `top`. -/
theorem intRect_component2_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 10 IntRect_component2_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i32 top, endSt) := by
  jvm_prove

/-- 39/46: `IntRect.component3()I` returns `right`. -/
theorem intRect_component3_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 10 IntRect_component3_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i32 right, endSt) := by
  jvm_prove

/-- 40/46: `IntRect.component4()I` returns `bottom`. -/
theorem intRect_component4_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 10 IntRect_component4_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i32 bottom, endSt) := by
  jvm_prove

/-- 41/46: `IntRect.copy(IIII)Landroidx/compose/ui/unit/IntRect;` allocates a new `IntRect`. -/
theorem intRect_copy_equiv (ol ot or_ ob left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 20 IntRect_copy_prog
        (intRectInitState [(0, .heapRef 0), (1, .i32 left), (2, .i32 top),
          (3, .i32 right), (4, .i32 bottom)] (intRectHeap ol ot or_ ob)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" = some (.i32 left) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" = some (.i32 top) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" = some (.i32 right) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" = some (.i32 bottom) := by
  jvm_prove

private def intRectCopyLocs (l t r b mask : UInt32) : Nat → JvmVal Unit
  | 0 => .heapRef 0
  | 1 => .i32 l
  | 2 => .i32 t
  | 3 => .i32 r
  | 4 => .i32 b
  | 5 => .i32 mask
  | 6 => .null
  | _ => .i32 0

private theorem intRect_copyLocs_init (ol ot or_ ob l t r b mask : UInt32) :
    (intRectInitState [(0, .heapRef 0), (1, .i32 l), (2, .i32 t),
      (3, .i32 r), (4, .i32 b), (5, .i32 mask), (6, .null)]
      (intRectHeap ol ot or_ ob)).locals = intRectCopyLocs l t r b mask := by
  funext n
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> rfl

private theorem intRect_copyLocs_set1 (l t r b mask l' : UInt32) :
    setLocal (intRectCopyLocs l t r b mask) 1 (.i32 l') = intRectCopyLocs l' t r b mask := by
  funext n
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> rfl

private theorem intRect_copyLocs_set2 (l t r b mask t' : UInt32) :
    setLocal (intRectCopyLocs l t r b mask) 2 (.i32 t') = intRectCopyLocs l t' r b mask := by
  funext n
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> rfl

private theorem intRect_copyLocs_set3 (l t r b mask r' : UInt32) :
    setLocal (intRectCopyLocs l t r b mask) 3 (.i32 r') = intRectCopyLocs l t r' b mask := by
  funext n
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> rfl

private theorem intRect_copyLocs_set4 (l t r b mask b' : UInt32) :
    setLocal (intRectCopyLocs l t r b mask) 4 (.i32 b') = intRectCopyLocs l t r b' mask := by
  funext n
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> rfl

private theorem intRect_copy_default_tail (f : Nat) (ol ot or_ ob l' t' r' b' mask : UInt32) :
    ∃ endSt,
      runJvmResFast intRectHooks (f + 8) IntRect_copy_default_prog 28
        (IntRect_copy_default_prog.drop 28)
        ⟨28, [], intRectCopyLocs l' t' r' b' mask, intRectHeap ol ot or_ ob, ()⟩ =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" = some (.i32 l') ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" = some (.i32 t') ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" = some (.i32 r') ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" = some (.i32 b') := by
  let hRes : JvmHeap Unit :=
    ((intRectHeap ol ot or_ ob).allocFast
      (.instance "androidx/compose/ui/unit/IntRect" [
        ("left", .i32 l'), ("top", .i32 t'), ("right", .i32 r'), ("bottom", .i32 b')])).2
  have hstep6 :
      runJvmResFast intRectHooks (f + 8) IntRect_copy_default_prog 28
        (IntRect_copy_default_prog.drop 28)
        ⟨28, [], intRectCopyLocs l' t' r' b' mask, intRectHeap ol ot or_ ob, ()⟩ =
      runJvmResFast intRectHooks (f + 2) IntRect_copy_default_prog 34 [.areturn]
        ⟨34, [.heapRef 1], intRectCopyLocs l' t' r' b' mask, hRes, ()⟩ :=
    runJvmResFast_of_stepFastN intRectHooks 6 (f + 8) IntRect_copy_default_prog 28
      (IntRect_copy_default_prog.drop 28)
      ⟨28, [], intRectCopyLocs l' t' r' b' mask, intRectHeap ol ot or_ ob, ()⟩
      (f + 2) 34 [.areturn] ⟨34, [.heapRef 1], intRectCopyLocs l' t' r' b' mask, hRes, ()⟩
      (by jvm_rfl)
  have hret :
      runJvmResFast intRectHooks (f + 2) IntRect_copy_default_prog 34 [.areturn]
        ⟨34, [.heapRef 1], intRectCopyLocs l' t' r' b' mask, hRes, ()⟩ =
      some (.heapRef 1, ⟨34, [.heapRef 1], intRectCopyLocs l' t' r' b' mask, hRes, ()⟩) := rfl
  exact ⟨⟨34, [.heapRef 1], intRectCopyLocs l' t' r' b' mask, hRes, ()⟩,
    hstep6.trans hret, rfl, rfl, rfl, rfl⟩

private theorem intRect_copy_default_stage3 (f : Nat) (ol ot or_ ob l' t' r' b mask : UInt32) :
    ∃ endSt,
      runJvmResFast intRectHooks (f + 16) IntRect_copy_default_prog 21
        (IntRect_copy_default_prog.drop 21)
        ⟨21, [], intRectCopyLocs l' t' r' b mask, intRectHeap ol ot or_ ob, ()⟩ =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" = some (.i32 l') ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" = some (.i32 t') ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" = some (.i32 r') ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" =
        some (.i32 (if mask &&& 8 == 0 then b else ob)) := by
  have hpre :
      runJvmResFast intRectHooks (f + 16) IntRect_copy_default_prog 21
        (IntRect_copy_default_prog.drop 21)
        ⟨21, [], intRectCopyLocs l' t' r' b mask, intRectHeap ol ot or_ ob, ()⟩ =
      runJvmResFast intRectHooks (f + 13) IntRect_copy_default_prog 24
        (.ifeq 28 :: IntRect_copy_default_prog.drop 25)
        ⟨24, [.i32 (mask &&& 8)], intRectCopyLocs l' t' r' b mask, intRectHeap ol ot or_ ob, ()⟩ :=
    runJvmResFast_of_stepFastN intRectHooks 3 (f + 16) IntRect_copy_default_prog 21
      (IntRect_copy_default_prog.drop 21)
      ⟨21, [], intRectCopyLocs l' t' r' b mask, intRectHeap ol ot or_ ob, ()⟩
      (f + 13) 24 (.ifeq 28 :: IntRect_copy_default_prog.drop 25)
      ⟨24, [.i32 (mask &&& 8)], intRectCopyLocs l' t' r' b mask, intRectHeap ol ot or_ ob, ()⟩
      (by jvm_rfl)
  rw [hpre]
  cases hm : (mask &&& 8 == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runJvmResFast_ifeq_fallthrough intRectHooks hm]
    have hstep :
        runJvmResFast intRectHooks (f + 12) IntRect_copy_default_prog 25
          (IntRect_copy_default_prog.drop 25)
          ⟨25, [], intRectCopyLocs l' t' r' b mask, intRectHeap ol ot or_ ob, ()⟩ =
        runJvmResFast intRectHooks ((f + 1) + 8) IntRect_copy_default_prog 28
          (IntRect_copy_default_prog.drop 28)
          ⟨28, [], setLocal (intRectCopyLocs l' t' r' b mask) 4 (.i32 ob),
            intRectHeap ol ot or_ ob, ()⟩ :=
      runJvmResFast_of_stepFastN intRectHooks 3 (f + 12) IntRect_copy_default_prog 25
        (IntRect_copy_default_prog.drop 25)
        ⟨25, [], intRectCopyLocs l' t' r' b mask, intRectHeap ol ot or_ ob, ()⟩
        ((f + 1) + 8) 28 (IntRect_copy_default_prog.drop 28)
        ⟨28, [], setLocal (intRectCopyLocs l' t' r' b mask) 4 (.i32 ob),
          intRectHeap ol ot or_ ob, ()⟩ (by jvm_rfl)
    rw [hstep, intRect_copyLocs_set4]
    exact intRect_copy_default_tail (f + 1) ol ot or_ ob l' t' r' ob mask
  · simp only [↓reduceIte]
    rw [runJvmResFast_ifeq_branch intRectHooks (beq_iff_eq.mp hm)]
    exact intRect_copy_default_tail (f + 4) ol ot or_ ob l' t' r' b mask

private theorem intRect_copy_default_stage2 (f : Nat) (ol ot or_ ob l' t' r b mask : UInt32) :
    ∃ endSt,
      runJvmResFast intRectHooks (f + 24) IntRect_copy_default_prog 14
        (IntRect_copy_default_prog.drop 14)
        ⟨14, [], intRectCopyLocs l' t' r b mask, intRectHeap ol ot or_ ob, ()⟩ =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" = some (.i32 l') ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" = some (.i32 t') ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" =
        some (.i32 (if mask &&& 4 == 0 then r else or_)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" =
        some (.i32 (if mask &&& 8 == 0 then b else ob)) := by
  have hpre :
      runJvmResFast intRectHooks (f + 24) IntRect_copy_default_prog 14
        (IntRect_copy_default_prog.drop 14)
        ⟨14, [], intRectCopyLocs l' t' r b mask, intRectHeap ol ot or_ ob, ()⟩ =
      runJvmResFast intRectHooks (f + 21) IntRect_copy_default_prog 17
        (.ifeq 21 :: IntRect_copy_default_prog.drop 18)
        ⟨17, [.i32 (mask &&& 4)], intRectCopyLocs l' t' r b mask, intRectHeap ol ot or_ ob, ()⟩ :=
    runJvmResFast_of_stepFastN intRectHooks 3 (f + 24) IntRect_copy_default_prog 14
      (IntRect_copy_default_prog.drop 14)
      ⟨14, [], intRectCopyLocs l' t' r b mask, intRectHeap ol ot or_ ob, ()⟩
      (f + 21) 17 (.ifeq 21 :: IntRect_copy_default_prog.drop 18)
      ⟨17, [.i32 (mask &&& 4)], intRectCopyLocs l' t' r b mask, intRectHeap ol ot or_ ob, ()⟩
      (by jvm_rfl)
  rw [hpre]
  cases hm : (mask &&& 4 == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runJvmResFast_ifeq_fallthrough intRectHooks hm]
    have hstep :
        runJvmResFast intRectHooks (f + 20) IntRect_copy_default_prog 18
          (IntRect_copy_default_prog.drop 18)
          ⟨18, [], intRectCopyLocs l' t' r b mask, intRectHeap ol ot or_ ob, ()⟩ =
        runJvmResFast intRectHooks ((f + 1) + 16) IntRect_copy_default_prog 21
          (IntRect_copy_default_prog.drop 21)
          ⟨21, [], setLocal (intRectCopyLocs l' t' r b mask) 3 (.i32 or_),
            intRectHeap ol ot or_ ob, ()⟩ :=
      runJvmResFast_of_stepFastN intRectHooks 3 (f + 20) IntRect_copy_default_prog 18
        (IntRect_copy_default_prog.drop 18)
        ⟨18, [], intRectCopyLocs l' t' r b mask, intRectHeap ol ot or_ ob, ()⟩
        ((f + 1) + 16) 21 (IntRect_copy_default_prog.drop 21)
        ⟨21, [], setLocal (intRectCopyLocs l' t' r b mask) 3 (.i32 or_),
          intRectHeap ol ot or_ ob, ()⟩ (by jvm_rfl)
    rw [hstep, intRect_copyLocs_set3]
    exact intRect_copy_default_stage3 (f + 1) ol ot or_ ob l' t' or_ b mask
  · simp only [↓reduceIte]
    rw [runJvmResFast_ifeq_branch intRectHooks (beq_iff_eq.mp hm)]
    exact intRect_copy_default_stage3 (f + 4) ol ot or_ ob l' t' r b mask

private theorem intRect_copy_default_stage1 (f : Nat) (ol ot or_ ob l' t r b mask : UInt32) :
    ∃ endSt,
      runJvmResFast intRectHooks (f + 32) IntRect_copy_default_prog 7
        (IntRect_copy_default_prog.drop 7)
        ⟨7, [], intRectCopyLocs l' t r b mask, intRectHeap ol ot or_ ob, ()⟩ =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" = some (.i32 l') ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" =
        some (.i32 (if mask &&& 2 == 0 then t else ot)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" =
        some (.i32 (if mask &&& 4 == 0 then r else or_)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" =
        some (.i32 (if mask &&& 8 == 0 then b else ob)) := by
  have hpre :
      runJvmResFast intRectHooks (f + 32) IntRect_copy_default_prog 7
        (IntRect_copy_default_prog.drop 7)
        ⟨7, [], intRectCopyLocs l' t r b mask, intRectHeap ol ot or_ ob, ()⟩ =
      runJvmResFast intRectHooks (f + 29) IntRect_copy_default_prog 10
        (.ifeq 14 :: IntRect_copy_default_prog.drop 11)
        ⟨10, [.i32 (mask &&& 2)], intRectCopyLocs l' t r b mask, intRectHeap ol ot or_ ob, ()⟩ :=
    runJvmResFast_of_stepFastN intRectHooks 3 (f + 32) IntRect_copy_default_prog 7
      (IntRect_copy_default_prog.drop 7)
      ⟨7, [], intRectCopyLocs l' t r b mask, intRectHeap ol ot or_ ob, ()⟩
      (f + 29) 10 (.ifeq 14 :: IntRect_copy_default_prog.drop 11)
      ⟨10, [.i32 (mask &&& 2)], intRectCopyLocs l' t r b mask, intRectHeap ol ot or_ ob, ()⟩
      (by jvm_rfl)
  rw [hpre]
  cases hm : (mask &&& 2 == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runJvmResFast_ifeq_fallthrough intRectHooks hm]
    have hstep :
        runJvmResFast intRectHooks (f + 28) IntRect_copy_default_prog 11
          (IntRect_copy_default_prog.drop 11)
          ⟨11, [], intRectCopyLocs l' t r b mask, intRectHeap ol ot or_ ob, ()⟩ =
        runJvmResFast intRectHooks ((f + 1) + 24) IntRect_copy_default_prog 14
          (IntRect_copy_default_prog.drop 14)
          ⟨14, [], setLocal (intRectCopyLocs l' t r b mask) 2 (.i32 ot),
            intRectHeap ol ot or_ ob, ()⟩ :=
      runJvmResFast_of_stepFastN intRectHooks 3 (f + 28) IntRect_copy_default_prog 11
        (IntRect_copy_default_prog.drop 11)
        ⟨11, [], intRectCopyLocs l' t r b mask, intRectHeap ol ot or_ ob, ()⟩
        ((f + 1) + 24) 14 (IntRect_copy_default_prog.drop 14)
        ⟨14, [], setLocal (intRectCopyLocs l' t r b mask) 2 (.i32 ot),
          intRectHeap ol ot or_ ob, ()⟩ (by jvm_rfl)
    rw [hstep, intRect_copyLocs_set2]
    exact intRect_copy_default_stage2 (f + 1) ol ot or_ ob l' ot r b mask
  · simp only [↓reduceIte]
    rw [runJvmResFast_ifeq_branch intRectHooks (beq_iff_eq.mp hm)]
    exact intRect_copy_default_stage2 (f + 4) ol ot or_ ob l' t r b mask

/-- 42/46: `IntRect.copy$default(IntRect, I, I, I, I, I, Object)IntRect` selects each field from
the receiver when its bit in `mask` (`1`, `2`, `4`, `8`) is set and from the argument otherwise. -/
theorem intRect_copy_default_equiv (ol ot or_ ob left top right bottom mask : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 40 IntRect_copy_default_prog
        (intRectInitState [(0, .heapRef 0), (1, .i32 left), (2, .i32 top),
          (3, .i32 right), (4, .i32 bottom), (5, .i32 mask), (6, .null)]
          (intRectHeap ol ot or_ ob)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" =
        some (.i32 (if mask &&& 1 == 0 then left else ol)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" =
        some (.i32 (if mask &&& 2 == 0 then top else ot)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" =
        some (.i32 (if mask &&& 4 == 0 then right else or_)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" =
        some (.i32 (if mask &&& 8 == 0 then bottom else ob)) := by
  let st0 := intRectInitState [(0, .heapRef 0), (1, .i32 left), (2, .i32 top),
    (3, .i32 right), (4, .i32 bottom), (5, .i32 mask), (6, .null)] (intRectHeap ol ot or_ ob)
  have hst0 : st0 = ⟨0, [], intRectCopyLocs left top right bottom mask,
      intRectHeap ol ot or_ ob, ()⟩ := by
    have hlocs := intRect_copyLocs_init ol ot or_ ob left top right bottom mask
    change JvmState.mk 0 [] st0.locals (intRectHeap ol ot or_ ob) () = _
    rw [hlocs]
  suffices hfast : ∃ endSt,
      runJvmResFast intRectHooks 40 IntRect_copy_default_prog 0 IntRect_copy_default_prog st0 =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" =
        some (.i32 (if mask &&& 1 == 0 then left else ol)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" =
        some (.i32 (if mask &&& 2 == 0 then top else ot)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" =
        some (.i32 (if mask &&& 4 == 0 then right else or_)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" =
        some (.i32 (if mask &&& 8 == 0 then bottom else ob)) by
    rcases hfast with ⟨endSt, hrun, hl, ht, hr, hb⟩
    exact ⟨endSt, runJvmRes_of_runJvmResFast0 intRectHooks 40 IntRect_copy_default_prog st0 _ rfl hrun,
      hl, ht, hr, hb⟩
  rw [hst0]
  have hpre :
      runJvmResFast intRectHooks 40 IntRect_copy_default_prog 0 IntRect_copy_default_prog
        ⟨0, [], intRectCopyLocs left top right bottom mask, intRectHeap ol ot or_ ob, ()⟩ =
      runJvmResFast intRectHooks 37 IntRect_copy_default_prog 3
        (.ifeq 7 :: IntRect_copy_default_prog.drop 4)
        ⟨3, [.i32 (mask &&& 1)], intRectCopyLocs left top right bottom mask,
          intRectHeap ol ot or_ ob, ()⟩ :=
    runJvmResFast_of_stepFastN intRectHooks 3 40 IntRect_copy_default_prog 0 IntRect_copy_default_prog
      ⟨0, [], intRectCopyLocs left top right bottom mask, intRectHeap ol ot or_ ob, ()⟩
      37 3 (.ifeq 7 :: IntRect_copy_default_prog.drop 4)
      ⟨3, [.i32 (mask &&& 1)], intRectCopyLocs left top right bottom mask,
        intRectHeap ol ot or_ ob, ()⟩ (by jvm_rfl)
  rw [hpre]
  cases hm : (mask &&& 1 == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runJvmResFast_ifeq_fallthrough intRectHooks hm]
    have hstep :
        runJvmResFast intRectHooks 36 IntRect_copy_default_prog 4
          (IntRect_copy_default_prog.drop 4)
          ⟨4, [], intRectCopyLocs left top right bottom mask, intRectHeap ol ot or_ ob, ()⟩ =
        runJvmResFast intRectHooks (1 + 32) IntRect_copy_default_prog 7
          (IntRect_copy_default_prog.drop 7)
          ⟨7, [], setLocal (intRectCopyLocs left top right bottom mask) 1 (.i32 ol),
            intRectHeap ol ot or_ ob, ()⟩ :=
      runJvmResFast_of_stepFastN intRectHooks 3 36 IntRect_copy_default_prog 4
        (IntRect_copy_default_prog.drop 4)
        ⟨4, [], intRectCopyLocs left top right bottom mask, intRectHeap ol ot or_ ob, ()⟩
        (1 + 32) 7 (IntRect_copy_default_prog.drop 7)
        ⟨7, [], setLocal (intRectCopyLocs left top right bottom mask) 1 (.i32 ol),
          intRectHeap ol ot or_ ob, ()⟩ (by jvm_rfl)
    rw [hstep, intRect_copyLocs_set1]
    exact intRect_copy_default_stage1 1 ol ot or_ ob ol top right bottom mask
  · simp only [↓reduceIte]
    rw [runJvmResFast_ifeq_branch intRectHooks (beq_iff_eq.mp hm)]
    exact intRect_copy_default_stage1 4 ol ot or_ ob left top right bottom mask

/-- 43/46: `IntRect.hashCode()I` computes `((left * 31 + top) * 31 + right) * 31 + bottom`. -/
theorem intRect_hashCode_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 40 IntRect_hashCode_prog
        (intRectInitState [(0, .heapRef 0)] (intRectHeap left top right bottom)) =
        some (.i32 (intRectHashCode left top right bottom), endSt) := by
  jvm_prove

/-- 44/46 (reflexive branch): `IntRect.equals(this)` returns `1`. -/
theorem intRect_equals_self_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 15 IntRect_equals_prog
        (intRectInitState [(0, .heapRef 0), (1, .heapRef 0)]
          (intRectHeap left top right bottom)) =
        some (.i32 1, endSt) := by
  jvm_prove

/-- 44/46 (`null` branch): `IntRect.equals(null)` returns `0`. -/
theorem intRect_equals_null_equiv (left top right bottom : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 15 IntRect_equals_prog
        (intRectInitState [(0, .heapRef 0), (1, .null)]
          (intRectHeap left top right bottom)) =
        some (.i32 0, endSt) := by
  jvm_prove

/-- 44/46 (non-`IntRect` branch): `IntRect.equals(Object())` returns `0`. -/
theorem intRect_equals_nonIntRect_equiv (left top right bottom : UInt32) :
    let h0 : JvmHeap Unit :=
      { objects := #[
          .instance "androidx/compose/ui/unit/IntRect" [
            ("left", .i32 left), ("top", .i32 top),
            ("right", .i32 right), ("bottom", .i32 bottom)],
          .instance "java/lang/Object" []] }
    ∃ endSt,
      runJvmRes intRectHooks 20 IntRect_equals_prog
        (intRectInitState [(0, .heapRef 0), (1, .heapRef 1)] h0) =
        some (.i32 0, endSt) := by
  intro h0
  jvm_prove

/-- 44/46 (distinct `IntRect` instances): `IntRect.equals(other)` compares all four fields. -/
theorem intRect_equals_equiv (l1 t1 r1 b1 l2 t2 r2 b2 : UInt32) :
    ∃ endSt,
      runJvmRes intRectHooks 60 IntRect_equals_prog
        (intRectInitState [(0, .heapRef 0), (1, .heapRef 1)]
          (intRectTwoHeap l1 t1 r1 b1 l2 t2 r2 b2)) =
        some (.i32 (if l1 == l2 && t1 == t2 && r1 == r2 && b1 == b2 then 1 else 0), endSt) := by
  by_cases hl : l1 = l2
  · by_cases ht : t1 = t2
    · by_cases hr : r1 = r2
      · by_cases hb : b1 = b2
        · subst hl; subst ht; subst hr; subst hb
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
          jvm_to_fast
          dsimp only [intRectInitState, initJvmState, intRectTwoHeap]
          jvm_auto_step
          rw [runJvmResFast_if_icmpeq_branch intRectHooks rfl]
          dsimp only [IntRect_equals_prog, List.drop]
          jvm_auto_step
          rw [runJvmResFast_if_icmpeq_branch intRectHooks rfl]
          dsimp only [IntRect_equals_prog, List.drop]
          jvm_auto_step
          rw [runJvmResFast_if_icmpeq_branch intRectHooks rfl]
          dsimp only [IntRect_equals_prog, List.drop]
          jvm_auto_step
          rw [runJvmResFast_if_icmpeq_branch intRectHooks rfl]
          dsimp only [IntRect_equals_prog, List.drop]
          jvm_auto_step
        · subst hl; subst ht; subst hr
          simp only [beq_self_eq_true, beq_false_of_ne hb, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          jvm_to_fast
          dsimp only [intRectInitState, initJvmState, intRectTwoHeap]
          jvm_auto_step
          rw [runJvmResFast_if_icmpeq_branch intRectHooks rfl]
          dsimp only [IntRect_equals_prog, List.drop]
          jvm_auto_step
          rw [runJvmResFast_if_icmpeq_branch intRectHooks rfl]
          dsimp only [IntRect_equals_prog, List.drop]
          jvm_auto_step
          rw [runJvmResFast_if_icmpeq_branch intRectHooks rfl]
          dsimp only [IntRect_equals_prog, List.drop]
          jvm_auto_step
          rw [runJvmResFast_if_icmpeq_fallthrough intRectHooks hb]
          jvm_auto_step
      · subst hl; subst ht
        simp only [beq_self_eq_true, beq_false_of_ne hr, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        jvm_to_fast
        dsimp only [intRectInitState, initJvmState, intRectTwoHeap]
        jvm_auto_step
        rw [runJvmResFast_if_icmpeq_branch intRectHooks rfl]
        dsimp only [IntRect_equals_prog, List.drop]
        jvm_auto_step
        rw [runJvmResFast_if_icmpeq_branch intRectHooks rfl]
        dsimp only [IntRect_equals_prog, List.drop]
        jvm_auto_step
        rw [runJvmResFast_if_icmpeq_fallthrough intRectHooks hr]
        jvm_auto_step
    · subst hl
      simp only [beq_self_eq_true, beq_false_of_ne ht, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      jvm_to_fast
      dsimp only [intRectInitState, initJvmState, intRectTwoHeap]
      jvm_auto_step
      rw [runJvmResFast_if_icmpeq_branch intRectHooks rfl]
      dsimp only [IntRect_equals_prog, List.drop]
      jvm_auto_step
      rw [runJvmResFast_if_icmpeq_fallthrough intRectHooks ht]
      jvm_auto_step
  · simp only [beq_false_of_ne hl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [intRectInitState, initJvmState, intRectTwoHeap]
    jvm_auto_step
    rw [runJvmResFast_if_icmpeq_fallthrough intRectHooks hl]
    jvm_auto_step

/-- 45/46: `IntRect.access$getZero$cp()Landroidx/compose/ui/unit/IntRect;` reads static `Zero`. -/
theorem intRect_access_getZero_cp_equiv (zeroVal : JvmVal Unit) :
    let h0 : JvmHeap Unit :=
      { statics := [("androidx/compose/ui/unit/IntRect", "Zero", zeroVal)] }
    ∃ endSt,
      runJvmRes intRectHooks 10 IntRect_access_getZero_cp_prog
        (intRectInitState [] h0) = some (zeroVal, endSt) := by
  intro h0
  jvm_prove

/-- 46/46: `IntRect.<clinit>()V` initializes static `Companion` and `Zero` `(0, 0, 0, 0)`. -/
theorem intRect_clinit_equiv :
    ∃ endSt,
      runJvmRes intRectHooks 25 IntRect_clinit_prog (intRectInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/unit/IntRect" "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance "androidx/compose/ui/unit/IntRect$Companion" []) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/unit/IntRect" "Zero" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" = some (.i32 0) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" = some (.i32 0) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" = some (.i32 0) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" = some (.i32 0) := by
  jvm_prove

end ExternalDeps.KotlinJvmVerification

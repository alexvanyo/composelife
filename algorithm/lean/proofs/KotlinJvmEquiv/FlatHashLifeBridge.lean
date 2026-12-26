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
import KotlinJvmBytecode
import models.FlatHashLifeBridgeModel
import theorems.FlatHashLifeBridgeModelTheorems
import proofs.KotlinJvmEquiv.BridgeHookUtil

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode
open Algorithm.KotlinModel

set_option maxRecDepth 12000

/-- Exact trailing-zero count helper for 64-bit values, returning a `Nat`. -/
def ctz64Nat : Nat → UInt64 → Nat → Nat
  | 0, _, acc => acc
  | k + 1, v, acc =>
    if (v &&& 1) != 0 then acc
    else ctz64Nat k (v >>> 1) (acc + 1)

/-- Exact 64-bit count of trailing zero bits, matching `java.lang.Long.numberOfTrailingZeros`. -/
def ctz64 (v : UInt64) : UInt32 :=
  (ctz64Nat 64 v 0).toUInt32

private theorem ctz64Nat_acc (k : Nat) (v : UInt64) (acc : Nat) :
    ctz64Nat k v acc = acc + ctz64Nat k v 0 := by
  induction k generalizing v acc with
  | zero => simp [ctz64Nat]
  | succ k ih =>
    simp only [ctz64Nat]
    split
    · omega
    · rw [ih (v >>> 1) (acc + 1), ih (v >>> 1) 1]
      omega

private theorem u64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_and_one_toNat (v : UInt64) : (v &&& 1).toNat = v.toNat % 2 := by
  change (v.toBitVec &&& 1#64).toNat = v.toBitVec.toNat % 2
  rw [BitVec.toNat_and]
  exact Nat.and_one_is_mod v.toBitVec.toNat

private theorem u64_shr_one_toNat (v : UInt64) : (v >>> 1).toNat = v.toNat / 2 := by
  rw [UInt64.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]

private theorem u64_one_shl_toNat (i : Nat) (hi : i < 64) :
    (((1 : UInt64) <<< i.toUInt64)).toNat = 2 ^ i := by
  rw [UInt64.toNat_shiftLeft]
  have hiNat : i.toUInt64.toNat = i := by
    simp only [Nat.toUInt64]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hi (by omega))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [hiNat, Nat.mod_eq_of_lt hi, Nat.shiftLeft_eq, h1, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hi)

private theorem ctz64Nat_spec (k : Nat) (v : UInt64) (hpos : 0 < v.toNat) (hlt : v.toNat < 2 ^ k) :
    ctz64Nat k v 0 < k ∧
    v.toNat.testBit (ctz64Nat k v 0) = true ∧
    ∀ j, j < ctz64Nat k v 0 → v.toNat.testBit j = false := by
  induction k generalizing v with
  | zero => simp at hlt; omega
  | succ k ih =>
    simp only [ctz64Nat]
    cases hb : ((v &&& 1) != 0) with
    | true =>
      have hne : (v &&& 1) ≠ 0 := bne_iff_ne.mp hb
      have hmod : v.toNat % 2 = 1 := by
        have h1 : (v &&& 1).toNat ≠ 0 := fun hz => hne (u64_eq_of_toNat_eq hz)
        rw [u64_and_one_toNat] at h1
        omega
      simp only [ite_true]
      refine ⟨Nat.zero_lt_succ k, ?_, fun j hj => by omega⟩
      rw [Nat.testBit_zero]
      exact decide_eq_true hmod
    | false =>
      have heq : (v &&& 1) = 0 := by simpa [bne] using hb
      have hmod : v.toNat % 2 = 0 := by
        have h0 : (v &&& 1).toNat = 0 := congrArg UInt64.toNat heq
        rw [u64_and_one_toNat] at h0
        exact h0
      have hpos' : 0 < (v >>> 1).toNat := by
        rw [u64_shr_one_toNat]
        omega
      have hlt' : (v >>> 1).toNat < 2 ^ k := by
        rw [u64_shr_one_toNat]
        rw [Nat.pow_succ] at hlt
        omega
      obtain ⟨hr_lt, hr_bit, hr_low⟩ := ih (v >>> 1) hpos' hlt'
      simp only [Bool.false_eq_true, ite_false]
      rw [ctz64Nat_acc k (v >>> 1) 1]
      refine ⟨by omega, ?_, ?_⟩
      · rw [Nat.add_comm, Nat.testBit_succ, ← u64_shr_one_toNat]
        exact hr_bit
      · intro j hj
        cases j with
        | zero =>
          rw [Nat.testBit_zero]
          exact decide_eq_false (by omega)
        | succ j' =>
          rw [Nat.testBit_succ, ← u64_shr_one_toNat]
          exact hr_low j' (by omega)

theorem ctz64_zero : ctz64 0 = 64 := rfl

theorem ctz64_spec (v : UInt64) (hv : v ≠ 0) :
    (ctz64 v).toNat < 64 ∧
    v.toNat.testBit (ctz64 v).toNat = true ∧
    ∀ j, j < (ctz64 v).toNat → v.toNat.testBit j = false := by
  have hpos : 0 < v.toNat := by
    cases h : v.toNat with
    | zero => exact absurd (u64_eq_of_toNat_eq h) hv
    | succ _ => exact Nat.zero_lt_succ _
  have hlt : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  obtain ⟨hr_lt, hr_bit, hr_low⟩ := ctz64Nat_spec 64 v hpos hlt
  have htoNat : (ctz64 v).toNat = ctz64Nat 64 v 0 := by
    unfold ctz64
    simp only [Nat.toUInt32]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hr_lt (by omega))
  rw [htoNat]
  exact ⟨hr_lt, hr_bit, hr_low⟩

theorem ctz64_one_shl (i : Fin 64) :
    ctz64 ((1 : UInt64) <<< i.val.toUInt64) = i.val.toUInt32 := by
  have hvNat : (((1 : UInt64) <<< i.val.toUInt64)).toNat = 2 ^ i.val :=
    u64_one_shl_toNat i.val i.isLt
  have hvNe : ((1 : UInt64) <<< i.val.toUInt64) ≠ 0 := by
    intro h
    have h0 : (((1 : UInt64) <<< i.val.toUInt64)).toNat = 0 := congrArg UInt64.toNat h
    rw [hvNat] at h0
    exact Nat.ne_of_gt (Nat.two_pow_pos i.val) h0
  obtain ⟨_, hbit, _⟩ := ctz64_spec _ hvNe
  rw [hvNat, Nat.testBit_two_pow] at hbit
  have heq : i.val = (ctz64 ((1 : UInt64) <<< i.val.toUInt64)).toNat := of_decide_eq_true hbit
  apply u32_eq_of_toNat_eq
  rw [← heq]
  simp only [Nat.toUInt32]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans i.isLt (by omega))).symm

theorem clearLowestBit64_eq_xor_ctz64 (v : UInt64) (hv : v ≠ 0) :
    clearLowestBit64 v = v ^^^ ((1 : UInt64) <<< (ctz64 v).toUInt64) := by
  obtain ⟨hk, hbit, hlow⟩ := ctz64_spec v hv
  let k := (ctz64 v).toNat
  have hmod : v.toNat % 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hjk : j < k
    · simp [hjk, hlow j hjk]
    · simp [hjk]
  have hdivMod : (v.toNat / 2 ^ k) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
    exact of_decide_eq_true hbit
  have hpowPos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hvDecomp : v.toNat = (v.toNat / 2 ^ k) * 2 ^ k := by
    have := Nat.div_add_mod v.toNat (2 ^ k)
    rw [hmod, Nat.add_zero, Nat.mul_comm] at this
    exact this.symm
  have hvPos : 0 < v.toNat := by
    cases h : v.toNat with
    | zero => exact absurd (u64_eq_of_toNat_eq h) hv
    | succ _ => exact Nat.zero_lt_succ _
  have hsubNat : (v - 1).toNat = v.toNat - 1 := by
    change (v.toBitVec - 1#64).toNat = v.toBitVec.toNat - 1
    rw [BitVec.toNat_sub]
    have hvPos' : 0 < v.toBitVec.toNat := hvPos
    have hlt : v.toBitVec.toNat < 2 ^ 64 := v.toBitVec.isLt
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1]
    have : 2 ^ 64 - 1 + v.toBitVec.toNat = 2 ^ 64 + (v.toBitVec.toNat - 1) := by omega
    rw [this, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hshlEq : ((1 : UInt64) <<< (ctz64 v).toUInt64).toNat = 2 ^ k := by
    have hconv : (ctz64 v).toUInt64 = k.toUInt64 := by
      apply u64_eq_of_toNat_eq
      simp only [UInt32.toNat_toUInt64, Nat.toUInt64]
      exact (Nat.mod_eq_of_lt (Nat.lt_trans hk (by omega))).symm
    rw [hconv]
    exact u64_one_shl_toNat k hk
  apply u64_eq_of_toNat_eq
  unfold clearLowestBit64
  change (v.toBitVec &&& (v - 1).toBitVec).toNat =
    (v.toBitVec ^^^ ((1 : UInt64) <<< (ctz64 v).toUInt64).toBitVec).toNat
  rw [BitVec.toNat_and, BitVec.toNat_xor]
  change (v.toNat &&& (v - 1).toNat) = (v.toNat ^^^ ((1 : UInt64) <<< (ctz64 v).toUInt64).toNat)
  rw [hsubNat, hshlEq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hltj : j < k
  · have hfj := hlow j hltj
    have hne : k ≠ j := by omega
    simp [hfj, hne]
  · by_cases heqj : j = k
    · rw [heqj]
      have hq := Nat.div_add_mod (v.toNat / 2 ^ k) 2
      rw [hdivMod] at hq
      let q := (v.toNat / 2 ^ k) / 2
      have hvq : v.toNat = 2 ^ k * (2 * q) + 2 ^ k := by
        rw [hvDecomp, ← hq, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 * q) (2 ^ k)]
      have hvSub : v.toNat - 1 = 2 ^ k * (2 * q) + (2 ^ k - 1) := by omega
      have hdivSub : (v.toNat - 1) / 2 ^ k = 2 * q := by
        rw [hvSub, Nat.mul_add_div hpowPos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hsubBit : (v.toNat - 1).testBit k = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hdivSub]
        exact decide_eq_false (by omega)
      have hbit' : v.toNat.testBit k = true := hbit
      rw [hsubBit, hbit']
      simp
    · have hgt : k < j := by omega
      have hne : k ≠ j := by omega
      have hq := Nat.div_add_mod (v.toNat / 2 ^ k) 2
      rw [hdivMod] at hq
      let q := (v.toNat / 2 ^ k) / 2
      have hpow1 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
      have hpow1Pos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
      have hvq : v.toNat = 2 ^ (k + 1) * q + 2 ^ k := by
        rw [hvDecomp, ← hq, Nat.add_mul, Nat.one_mul, hpow1]
        have hmul : 2 * q * 2 ^ k = 2 ^ k * 2 * q := by
          rw [Nat.mul_comm (2 * q) (2 ^ k), ← Nat.mul_assoc]
        rw [hmul]
      have hvSub : v.toNat - 1 = 2 ^ (k + 1) * q + (2 ^ k - 1) := by omega
      have hdiv1Eq : (v.toNat - 1) / 2 ^ (k + 1) = v.toNat / 2 ^ (k + 1) := by
        rw [hvSub, hvq, Nat.mul_add_div hpow1Pos, Nat.mul_add_div hpow1Pos,
          Nat.div_eq_of_lt (by rw [hpow1]; omega),
          Nat.div_eq_of_lt (by rw [hpow1]; omega)]
      have hdivJEq : (v.toNat - 1) / 2 ^ j = v.toNat / 2 ^ j := by
        have hd : j = (k + 1) + (j - (k + 1)) := by omega
        rw [hd, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv1Eq]
      have hsubBit : (v.toNat - 1).testBit j = v.toNat.testBit j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdivJEq]
      simp [hsubBit, hne]

theorem clearLowestBit64_lt (v : UInt64) (hv : v ≠ 0) :
    clearLowestBit64 v < v := by
  have hvPos : 0 < v.toNat := by
    cases h : v.toNat with
    | zero => exact absurd (u64_eq_of_toNat_eq h) hv
    | succ _ => exact Nat.zero_lt_succ _
  have hsubNat : (v - 1).toNat = v.toNat - 1 := by
    change (v.toBitVec - 1#64).toNat = v.toBitVec.toNat - 1
    rw [BitVec.toNat_sub]
    have hvPos' : 0 < v.toBitVec.toNat := hvPos
    have hlt : v.toBitVec.toNat < 2 ^ 64 := v.toBitVec.isLt
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1]
    have : 2 ^ 64 - 1 + v.toBitVec.toNat = 2 ^ 64 + (v.toBitVec.toNat - 1) := by omega
    rw [this, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  change (clearLowestBit64 v).toNat < v.toNat
  unfold clearLowestBit64
  have hle : (v &&& (v - 1)).toNat ≤ (v - 1).toNat := by
    change (v.toBitVec &&& (v - 1).toBitVec).toNat ≤ (v - 1).toBitVec.toNat
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  omega

theorem clearLowestBit64_testBit_ctz (v : UInt64) (hv : v ≠ 0) :
    (clearLowestBit64 v).toNat.testBit (ctz64 v).toNat = false := by
  obtain ⟨hk, hbit, _⟩ := ctz64_spec v hv
  rw [clearLowestBit64_eq_xor_ctz64 v hv]
  change (v.toBitVec ^^^ ((1 : UInt64) <<< (ctz64 v).toUInt64).toBitVec).toNat.testBit (ctz64 v).toNat = false
  rw [BitVec.toNat_xor, Nat.testBit_xor]
  have hconv : (ctz64 v).toUInt64 = (ctz64 v).toNat.toUInt64 := by
    apply u64_eq_of_toNat_eq
    simp only [UInt32.toNat_toUInt64, Nat.toUInt64]
    exact (Nat.mod_eq_of_lt (Nat.lt_trans hk (by omega))).symm
  have hshl : (((1 : UInt64) <<< (ctz64 v).toUInt64)).toNat = 2 ^ (ctz64 v).toNat := by
    rw [hconv]
    exact u64_one_shl_toNat (ctz64 v).toNat hk
  change (v.toNat.testBit (ctz64 v).toNat ^^ (((1 : UInt64) <<< (ctz64 v).toUInt64)).toNat.testBit (ctz64 v).toNat) = false
  rw [hshl, Nat.testBit_two_pow, hbit]
  simp

/-- Extension values for `FlatHashLifeCellState.kt` JVM bytecode proofs. -/
inductive FlatBridgeExt where
  | arena (id : Nat)
  | cellState (cells : List UInt64) (sizeOverride : Option UInt32)
  | offsetSet (cells : List UInt64) (sizeOverride : Option UInt32)
  | boxedOffset (packed : UInt64)
  | boxedInt (v : UInt32)
  | boxedUInt (v : UInt32)
  | boxedULong (v : UInt64)
  | macroCell (id : Nat)
  | level4 (nw ne sw se : UInt64)
  | cellNode (id nw ne sw se : Nat)
  | hashLifeState (off : UInt64) (mc : FlatBridgeExt)
  | cursorStack (done : Bool) (id : Nat)
  | intRect (l t r b : UInt32)
  | cellPopArr (pops : Array UInt64)
  | pairVal (a b : FlatBridgeExt)
  | iterRef (id : Nat)
  | leafFrame (bits x0 y0 : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Auxiliary heap state for `FlatHashLifeCellState.kt` proofs.
Every hook is parameterized by its actual JVM arguments and keyed per arena / map instance. -/
structure FlatBridgeHeap where
  l4CountOf : Nat → UInt32 := fun _ => 0
  cellCountOf : Nat → UInt32 := fun _ => 0
  remapL4SizeOf : Nat → UInt32 := fun _ => 256
  remapCellSizeOf : Nat → UInt32 := fun _ => 256
  overflowOf : Nat → UInt32 := fun _ => 0
  rootFitsFn : Nat → UInt32 → UInt32 → UInt32 → Bool := fun _ _ _ _ => true
  cellCursorStartFn : Nat → UInt32 → UInt32 → UInt32 → Bool × Nat := fun _ _ _ _ => (false, 0)
  emitsPastXFn : Nat → Bool → Nat → Bool := fun _ _ _ => false
  emitsPastYFn : Nat → Bool → Nat → Bool := fun _ _ _ => false
  containsCellFn : Nat → UInt32 → UInt64 → UInt64 → Bool := fun _ _ _ _ => false
  containsOffsetFn : Nat → UInt64 → Bool := fun _ _ => false
  importNeedsChildrenFn : FlatBridgeExt → Bool := fun
    | .cellNode _ _ _ _ _ => true
    | _ => false
  importNodeFn : Nat → FlatBridgeExt → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 :=
    fun _ _ _ _ _ _ => 7
  importLevel4Fn : Nat → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 × UInt32 × UInt32 :=
    fun _ x y _ _ _ _ => (x, y, 7)
  memoMaps : List (Nat × List (FlatBridgeExt × UInt32)) := []
  internFn : Nat → Nat → FlatBridgeExt → UInt32 := fun _ _ _ => 7
  internDagFn : Nat → UInt64 → FlatBridgeExt → Option (UInt64 × UInt32) := fun _ off _ => some (off, 7)
  leafChunkKeyFn : UInt64 → UInt64 → UInt32 → UInt64 := fun _ _ _ => 0
  leafRowMaskFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt64 :=
    fun _ _ _ _ _ _ _ _ => 0
  cellPop : Array UInt64 := #[42]
  cellsToMacroCellFn : Array UInt64 → UInt64 × UInt64 × Nat := fun _ => (flatKeyBias, flatKeyBias, 0)
  toHashLifeFn : Nat → UInt32 → UInt64 → UInt64 × FlatBridgeExt :=
    fun _ rid off => (off, .macroCell rid.toNat)
  withCellFn : UInt64 → FlatBridgeExt → UInt64 → Bool → List UInt64 :=
    fun _ _ cell alive => if alive then [cell] else []
  cursorSteps : List (UInt64 × UInt64 × UInt64 × Bool) := []
  iters : List (Nat × List (Jvm.JvmVal FlatBridgeExt)) := []
  nextIterId : Nat := 0
  hashSets : List (Nat × List UInt64) := []
  nextHashSetId : Nat := 0
  nextResult : UInt64 := 0
  initEmptyCalledFor : List Nat := []
  deriving Inhabited

abbrev FBVal := Jvm.JvmVal FlatBridgeExt
abbrev FBState := Jvm.JvmState FlatBridgeExt FlatBridgeHeap

def initFBState (slots : List (Nat × FBVal)) (hp : FlatBridgeHeap := {})
    (jh : Jvm.JvmHeap FlatBridgeExt := {}) : FBState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def flatStateCls : String := "com/alexvanyo/composelife/model/FlatHashLifeCellState"
private def flatAliveCls : String := "com/alexvanyo/composelife/model/FlatHashLifeCellState$aliveCells$1"
private def flatWinCls : String :=
  "com/alexvanyo/composelife/model/FlatHashLifeCellState$getAliveCellsInWindow-buPXSGY$$inlined$Iterable$1"
private def cursorCls : String := "com/alexvanyo/composelife/model/CellCursorIterator"
def allIterCls : String := "com/alexvanyo/composelife/model/AllCellsIterator"
def winIterCls : String := "com/alexvanyo/composelife/model/WindowCellsIterator"
private def idKeyCls : String := "com/alexvanyo/composelife/model/IdentityKey"
def arenaCls : String := "com/alexvanyo/composelife/algorithm/FlatHashLifeArena"
private def hlStateCls : String := "com/alexvanyo/composelife/model/HashLifeCellState"
private def arenaExCls : String := "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException"
def cellFrameCls : String := "com/alexvanyo/composelife/algorithm/CellFrame"
def cellFrameNodeCls : String := "com/alexvanyo/composelife/algorithm/CellFrame$Node"
def cellFrameL4Cls : String := "com/alexvanyo/composelife/algorithm/CellFrame$L4"
def cellFrameLeafCls : String := "com/alexvanyo/composelife/algorithm/CellFrame$Leaf"

def fbIsSubtype (sub sup : String) : Bool :=
  bridgeStdIsSubtypeOf sub sup ||
  (sub == flatStateCls && sup == "com/alexvanyo/composelife/model/CellState") ||
  (sub == hlStateCls && sup == "com/alexvanyo/composelife/model/CellState") ||
  (sub == flatAliveCls && (sup == "java/util/Set" || sup == "java/lang/Iterable" || sup == "java/util/Collection")) ||
  (sub == flatWinCls && sup == "java/lang/Iterable") ||
  (sub == allIterCls && sup == cursorCls) ||
  (sub == winIterCls && sup == cursorCls) ||
  ((sub == cellFrameNodeCls || sub == cellFrameL4Cls || sub == cellFrameLeafCls) && sup == cellFrameCls) ||
  (sub == "java/util/LinkedHashMap" && sup == "java/util/Map") ||
  (sub == "java/util/HashSet" && (sup == "java/util/Set" || sup == "java/util/Collection" || sup == "java/lang/Iterable"))

def fbGetField? (jh : Jvm.JvmHeap FlatBridgeExt) (addr : Nat) (field : String) : Option FBVal :=
  match jh.get? addr with
  | some (.instance _ fields) => (fields.find? (fun (f, _) => f == field)).map Prod.snd
  | _ => none

private def fbSetFieldInList (field : String) (v : FBVal) :
    List (Jvm.HeapObj FlatBridgeExt) → Nat → Option (List (Jvm.HeapObj FlatBridgeExt))
  | [], _ => none
  | obj :: objs, 0 =>
    match obj with
    | .instance objCls fields =>
      some (.instance objCls ((field, v) :: fields.filter (fun (f, _) => f != field)) :: objs)
    | _ => none
  | obj :: objs, n + 1 =>
    (fbSetFieldInList field v objs n).map (obj :: ·)

private def fbSetField (jh : Jvm.JvmHeap FlatBridgeExt) (addr : Nat) (field : String) (v : FBVal) :
    Option (Jvm.JvmHeap FlatBridgeExt) :=
  match jh with
  | ⟨⟨objs⟩, statics⟩ =>
    (fbSetFieldInList field v objs addr).map fun objs' => ⟨⟨objs'⟩, statics⟩

private def fbInitInstanceInList (cls : String) (newFields : List (String × FBVal)) :
    List (Jvm.HeapObj FlatBridgeExt) → Nat → Option (List (Jvm.HeapObj FlatBridgeExt))
  | [], _ => none
  | obj :: objs, 0 =>
    match obj with
    | .instance objCls _ =>
      if objCls == cls || fbIsSubtype objCls cls then
        some (.instance objCls newFields :: objs)
      else none
    | _ => none
  | obj :: objs, n + 1 =>
    (fbInitInstanceInList cls newFields objs n).map (obj :: ·)

private def fbInitInstance (jh : Jvm.JvmHeap FlatBridgeExt) (addr : Nat) (cls : String)
    (newFields : List (String × FBVal)) : Option (Jvm.JvmHeap FlatBridgeExt) :=
  match jh with
  | ⟨⟨objs⟩, statics⟩ =>
    (fbInitInstanceInList cls newFields objs addr).map fun objs' => ⟨⟨objs'⟩, statics⟩

def isInstanceOfCls (jh : Jvm.JvmHeap FlatBridgeExt) (cls : String) (addr : Nat) : Bool :=
  match jh.get? addr with
  | some (.instance objCls _) => objCls == cls || fbIsSubtype objCls cls
  | _ => false

private def arenaIdOf? (jh : Jvm.JvmHeap FlatBridgeExt) : FBVal → Option Nat
  | .ext (.arena id) => some id
  | .heapRef addr => if isInstanceOfCls jh arenaCls addr then some addr else none
  | _ => none

private def macroCellExtOf? : FBVal → Option FlatBridgeExt
  | .ext e@(.macroCell _) | .ext e@(.level4 _ _ _ _) | .ext e@(.cellNode _ _ _ _ _) => some e
  | _ => none

private def isArenaVal (jh : Jvm.JvmHeap FlatBridgeExt) (v : FBVal) : Bool :=
  (arenaIdOf? jh v).isSome

private def isMacroCellVal (v : FBVal) : Bool :=
  (macroCellExtOf? v).isSome

private def fbBeqRefExt : FlatBridgeExt → FlatBridgeExt → Option Bool
  | .macroCell a, .macroCell b => some (a == b)
  | .cellNode a nw1 ne1 sw1 se1, .cellNode b nw2 ne2 sw2 se2 =>
    if a != b then some false
    else if nw1 == nw2 && ne1 == ne2 && sw1 == sw2 && se1 == se2 then some true
    else none
  | .arena a, .arena b => some (a == b)
  | .iterRef a, .iterRef b => some (a == b)
  | .cellNode _ _ _ _ _, .level4 _ _ _ _ | .level4 _ _ _ _, .cellNode _ _ _ _ _ => some false
  | _, _ => none

private def fbIdentityMacroCell? : FlatBridgeExt → Option FlatBridgeExt
  | .macroCell id => some (.macroCell id)
  | .cellNode id nw ne sw se => some (.cellNode id nw ne sw se)
  | _ => none

private def fbMemoFind? (k : FlatBridgeExt) : List (FlatBridgeExt × UInt32) → Option (Option UInt32)
  | [] => some none
  | (ek, ev) :: rest =>
    match fbBeqRefExt ek k with
    | some true => some (some ev)
    | some false => fbMemoFind? k rest
    | none => none

private def fbMemoFilterNe? (k : FlatBridgeExt) :
    List (FlatBridgeExt × UInt32) → Option (List (FlatBridgeExt × UInt32))
  | [] => some []
  | (ek, ev) :: rest =>
    match fbBeqRefExt ek k with
    | some true => fbMemoFilterNe? k rest
    | some false => (fbMemoFilterNe? k rest).map ((ek, ev) :: ·)
    | none => none

def fbMemoGet (hp : FlatBridgeHeap) (mapAddr : Nat) (k : FlatBridgeExt) : Option UInt32 :=
  match hp.memoMaps.find? (fun p => p.1 == mapAddr) with
  | some (_, entries) => (fbMemoFind? k entries).join
  | none => none

private def fbMemoGetChecked? (hp : FlatBridgeHeap) (mapAddr : Nat) (k : FlatBridgeExt) :
    Option (Option UInt32) :=
  match hp.memoMaps.find? (fun p => p.1 == mapAddr) with
  | some (_, entries) => fbMemoFind? k entries
  | none => some none

private def fbMemoPutChecked? (hp : FlatBridgeHeap) (mapAddr : Nat) (k : FlatBridgeExt) (v : UInt32) :
    Option (Option UInt32 × FlatBridgeHeap) :=
  let entries := match hp.memoMaps.find? (fun p => p.1 == mapAddr) with
    | some (_, es) => es
    | none => []
  match fbMemoFind? k entries, fbMemoFilterNe? k entries with
  | some prev, some filtered =>
    let entries' := (k, v) :: filtered
    let maps' := (mapAddr, entries') :: hp.memoMaps.filter (fun p => p.1 != mapAddr)
    some (prev, { hp with memoMaps := maps' })
  | _, _ => none

private def fbUpdateArenaU32 (f : Nat → UInt32) (arId : Nat) (v : UInt32) : Nat → UInt32 :=
  fun id => if id == arId then v else f id

private def arenaInitFields
    (l4Nw l4Ne l4Sw l4Se l4StepRes l4HasRes l4Buckets l4Next : Nat) (l4Count l4Mask : UInt32)
    (cellNw cellNe cellSw cellSe cellLevel cellPop cellStepRes cellBuckets cellNext : Nat)
    (cellCount cellMask : UInt32) (remapL4 remapCell : Nat) (overflow : UInt32) :
    List (String × FBVal) :=
  [("l4Nw", .heapRef l4Nw), ("l4Ne", .heapRef l4Ne), ("l4Sw", .heapRef l4Sw), ("l4Se", .heapRef l4Se),
   ("l4StepRes", .heapRef l4StepRes), ("l4HasRes", .heapRef l4HasRes),
   ("l4Buckets", .heapRef l4Buckets), ("l4Next", .heapRef l4Next),
   ("l4Count", .i32 l4Count), ("l4Mask", .i32 l4Mask),
   ("cellNw", .heapRef cellNw), ("cellNe", .heapRef cellNe),
   ("cellSw", .heapRef cellSw), ("cellSe", .heapRef cellSe),
   ("cellLevel", .heapRef cellLevel), ("cellPop", .heapRef cellPop),
   ("cellStepRes", .heapRef cellStepRes), ("cellBuckets", .heapRef cellBuckets),
   ("cellNext", .heapRef cellNext), ("cellCount", .i32 cellCount), ("cellMask", .i32 cellMask),
   ("remapL4", .heapRef remapL4), ("remapCell", .heapRef remapCell), ("overflow", .i32 overflow)]

private def isLongArrayRef (jh : Jvm.JvmHeap FlatBridgeExt) (addr : Nat) : Bool :=
  match jh.get? addr with
  | some (.longArray _) => true
  | _ => false

private def isIntArrayRef (jh : Jvm.JvmHeap FlatBridgeExt) (addr : Nat) : Bool :=
  match jh.get? addr with
  | some (.intArray _) => true
  | _ => false

private def isByteArrayRef (jh : Jvm.JvmHeap FlatBridgeExt) (addr : Nat) : Bool :=
  match jh.get? addr with
  | some (.byteArray _) => true
  | _ => false

private def fbGetIter (hp : FlatBridgeHeap) (id : Nat) : List FBVal :=
  match hp.iters.find? (fun p => p.1 == id) with
  | some (_, xs) => xs
  | none => []

private def fbSetIter (hp : FlatBridgeHeap) (id : Nat) (xs : List FBVal) : FlatBridgeHeap :=
  { hp with iters := (id, xs) :: hp.iters.filter (fun p => p.1 != id) }

private def fbGetHashSet (hp : FlatBridgeHeap) (id : Nat) : List UInt64 :=
  match hp.hashSets.find? (fun p => p.1 == id) with
  | some (_, xs) => xs
  | none => []

private def fbSetHashSet (hp : FlatBridgeHeap) (id : Nat) (xs : List UInt64) : FlatBridgeHeap :=
  { hp with hashSets := (id, xs) :: hp.hashSets.filter (fun p => p.1 != id) }

private def fbArenaCellPop? (jh : Jvm.JvmHeap FlatBridgeExt) (hp : FlatBridgeHeap) : FBVal → Option (Array UInt64)
  | .ext (.arena _) => some hp.cellPop
  | .heapRef addr =>
    if isInstanceOfCls jh arenaCls addr then
      match fbGetField? jh addr "cellPop" with
      | some (.heapRef popAddr) =>
        match jh.get? popAddr with
        | some (.longArray arr) => some arr
        | _ => none
      | some (.ext (.cellPopArr arr)) => some arr
      | _ => none
    else none
  | _ => none

private def fbULongArrayGet (arr : Array UInt64) (idx : UInt32) : Option UInt64 :=
  if h : !idx.toBitVec.slt 0#32 ∧ idx.toNat < arr.size then
    some (arr[idx.toNat]'(h.2))
  else none

private theorem fbULongArrayGet_of_lt (arr : Array UInt64) (idx : UInt32)
    (h1 : !idx.toBitVec.slt 0#32) (h2 : idx.toNat < arr.size) :
    fbULongArrayGet arr idx = some (arr[idx.toNat]'h2) := by
  unfold fbULongArrayGet
  rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]

private def fbInvokeStatic (st : FBState) (cls method desc : String) (args : List FBVal) :
    Option (Option FBVal × Jvm.JvmHeap FlatBridgeExt × FlatBridgeHeap) :=
  match cls, method, desc, args with
  | "kotlin/ULong", "equals-impl", "(JLjava/lang/Object;)Z", [.i64 a, .boxedULong b]
  | "kotlin/ULong", "equals-impl", "(JLjava/lang/Object;)Z", [.i64 a, .ext (.boxedULong b)] =>
    some (some (.i32 (if a == b then 1 else 0)), st.jvmHeap, st.heap)
  | "kotlin/ULong", "equals-impl", "(JLjava/lang/Object;)Z", [.i64 _, .null] =>
    some (some (.i32 0), st.jvmHeap, st.heap)
  | "kotlin/ULongArray", "constructor-impl", "(I)[J", [.i32 n] =>
    if n.toBitVec.slt 0#32 then none
    else
      let (arrAddr, jh') := st.jvmHeap.alloc (.longArray (Array.replicate n.toNat 0))
      some (some (.heapRef arrAddr), jh', st.heap)
  | "kotlin/ULongArray", "get-s-VKNKU", "([JI)J", [.ext (.cellPopArr arr), .i32 idx] =>
    (fbULongArrayGet arr idx).map (fun v => (some (.i64 v), st.jvmHeap, st.heap))
  | "kotlin/ULongArray", "get-s-VKNKU", "([JI)J", [.heapRef addr, .i32 idx] =>
    match st.jvmHeap.get? addr with
    | some (.longArray arr) =>
      (fbULongArrayGet arr idx).map (fun v => (some (.i64 v), st.jvmHeap, st.heap))
    | _ => none
  | "kotlin/ULongArray", "set-k8EXiF4", "([JIJ)V", [.heapRef addr, .i32 idx, .i64 v] =>
    match st.jvmHeap.get? addr with
    | some (.longArray arr) =>
      if h : !idx.toBitVec.slt 0#32 ∧ idx.toNat < arr.size then
        let jh' := st.jvmHeap.set addr (.longArray (arr.set idx.toNat v h.2))
        some (none, jh', st.heap)
      else none
    | _ => none
  | "kotlin/UIntArray", "constructor-impl", "([I)[I", [.heapRef addr] =>
    if isIntArrayRef st.jvmHeap addr then
      some (some (.heapRef addr), st.jvmHeap, st.heap)
    else none
  | "kotlin/UByteArray", "get-w2LRezQ", "([BI)B", [.heapRef addr, .i32 idx] =>
    match st.jvmHeap.get? addr with
    | some (.byteArray arr) =>
      if h : !idx.toBitVec.slt 0#32 ∧ idx.toNat < arr.size then
        some (some (.i32 (UInt32.ofBitVec ((arr[idx.toNat]'h.2).toBitVec.signExtend 32))), st.jvmHeap, st.heap)
      else none
    | _ => none
  | "kotlin/UIntArray", "get-pVg5ArA", "([II)I", [.heapRef addr, .i32 idx] =>
    match st.jvmHeap.get? addr with
    | some (.intArray arr) =>
      if h : !idx.toBitVec.slt 0#32 ∧ idx.toNat < arr.size then
        some (some (.i32 (arr[idx.toNat]'h.2)), st.jvmHeap, st.heap)
      else none
    | _ => none
  | "com/alexvanyo/composelife/model/CellWindow", "getLeft-impl", "(Landroidx/compose/ui/unit/IntRect;)I",
      [.ext (.intRect l _ _ _)] =>
    some (some (.i32 l), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/CellWindow", "getTop-impl", "(Landroidx/compose/ui/unit/IntRect;)I",
      [.ext (.intRect _ t _ _)] =>
    some (some (.i32 t), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/CellWindow", "getRight-impl", "(Landroidx/compose/ui/unit/IntRect;)I",
      [.ext (.intRect _ _ r _)] =>
    some (some (.i32 r), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/CellWindow", "getBottom-impl", "(Landroidx/compose/ui/unit/IntRect;)I",
      [.ext (.intRect _ _ _ b)] =>
    some (some (.i32 b), st.jvmHeap, st.heap)
  | "androidx/compose/ui/unit/IntOffset", "constructor-impl", "(J)J", [.i64 v] =>
    some (some (.i64 v), st.jvmHeap, st.heap)
  | "androidx/compose/ui/unit/IntOffset", "box-impl", "(J)Landroidx/compose/ui/unit/IntOffset;", [.i64 v] =>
    some (some (.ext (.boxedOffset v)), st.jvmHeap, st.heap)
  | "androidx/compose/ui/unit/IntOffset", "getX-impl", "(J)I", [.i64 p] =>
    some (some (.i32 (unpackIntOffsetX p)), st.jvmHeap, st.heap)
  | "androidx/compose/ui/unit/IntOffset", "getY-impl", "(J)I", [.i64 p] =>
    some (some (.i32 (unpackIntOffsetY p)), st.jvmHeap, st.heap)
  | "androidx/compose/ui/unit/IntOffset", "plus-qkQi6aY", "(JJ)J", [.i64 a, .i64 b] =>
    some (some (.i64 (addIntOffset a b)), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "cellKeyOf--gyyYBs", "(J)J", [.i64 off] =>
    some (some (.i64 (cellKeyOfModel off)), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "keyCoordinate-VKZWuLQ", "(J)I", [.i64 bits] =>
    some (some (.i32 (keyCoordinateModel bits)), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "keyCell-VKZWuLQ", "(J)J", [.i64 k] =>
    some (some (.i64 (keyCellModel k)), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "access$keyCell-VKZWuLQ", "(J)J", [.i64 k] =>
    some (some (.i64 (keyCellModel k)), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "emitsAnyCellPastX", _,
      [ar, .ext (.cursorStack d cid)]
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "access$emitsAnyCellPastX", _,
      [ar, .ext (.cursorStack d cid)] =>
    match arenaIdOf? st.jvmHeap ar with
    | some arId =>
      some (some (.i32 (if st.heap.emitsPastXFn arId d cid then 1 else 0)), st.jvmHeap, st.heap)
    | none => none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "emitsAnyCellPastY", _,
      [ar, .ext (.cursorStack d cid)]
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "access$emitsAnyCellPastY", _,
      [ar, .ext (.cursorStack d cid)] =>
    match arenaIdOf? st.jvmHeap ar with
    | some arId =>
      some (some (.i32 (if st.heap.emitsPastYFn arId d cid then 1 else 0)), st.jvmHeap, st.heap)
    | none => none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "internMacroCellDag", _,
      [.heapRef hlAddr, ar] =>
    match arenaIdOf? st.jvmHeap ar with
    | some arId =>
      if isInstanceOfCls st.jvmHeap hlStateCls hlAddr then
        match fbGetField? st.jvmHeap hlAddr "offset", fbGetField? st.jvmHeap hlAddr "macroCell" with
        | some (.i64 off), some mcVal =>
          match macroCellExtOf? mcVal with
          | some mc =>
            let retVal : FBVal :=
              match st.heap.internDagFn arId off mc with
              | some (outOff, rid) => .ext (.pairVal (.boxedOffset outOff) (.boxedUInt rid))
              | none => .null
            some (some retVal, st.jvmHeap, st.heap)
          | none => none
        | _, _ => none
      else none
    | none => none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "internMacroCellDag$intern", _,
      [.heapRef mapAddr, ar, mcVal] =>
    match arenaIdOf? st.jvmHeap ar, macroCellExtOf? mcVal with
    | some arId, some mc =>
      if isInstanceOfCls st.jvmHeap "java/util/Map" mapAddr then
        some (some (.i32 (st.heap.internFn mapAddr arId mc)), st.jvmHeap, st.heap)
      else none
    | _, _ => none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt", "f_Algorithm_cellsToMacroCell-QwZRm1k", _,
      [.heapRef arrAddr] =>
    match st.jvmHeap.get? arrAddr with
    | some (.longArray keys) =>
      let res := st.heap.cellsToMacroCellFn keys
      some (some (.ext (.pairVal (.boxedULong res.1) (.pairVal (.boxedULong res.2.1) (.macroCell res.2.2)))),
        st.jvmHeap, st.heap)
    | _ => none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt", "f_Algorithm_importNeedsChildren", _, [mcVal] =>
    match macroCellExtOf? mcVal with
    | some mc =>
      some (some (.i32 (if st.heap.importNeedsChildrenFn mc then 1 else 0)), st.jvmHeap, st.heap)
    | none => none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt", "f_Algorithm_cellCursorDone", _,
      [.ext (.cursorStack d _)] =>
    some (some (.i32 (if d then 1 else 0)), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt", "f_Algorithm_cellCursorDone", _,
      [.heapRef arrAddr] =>
    match st.jvmHeap.objects[arrAddr]? with
    | some (Jvm.HeapObj.objArray _ elems) =>
      match (elems[0]? : Option FBVal) with
      | some (Jvm.JvmVal.boxedInt tag) =>
        some (some (.i32 (if tag == 0 then 1 else 0)), st.jvmHeap, st.heap)
      | some (Jvm.JvmVal.ext (.boxedInt tag)) =>
        some (some (.i32 (if tag == 0 then 1 else 0)), st.jvmHeap, st.heap)
      | _ => none
    | _ => none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt", "f_Algorithm_leafRowMask-kBM7J_4",
      "(JJJJJJJI)J", [.i64 bits, .i64 x0, .i64 y0, .i64 minX, .i64 minY, .i64 maxX, .i64 maxY, .i32 flag] =>
    some (some (.i64 (st.heap.leafRowMaskFn bits x0 y0 minX minY maxX maxY flag)), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt", "f_Algorithm_leafChunkKey-jXDDuk8", "(JJI)J",
      [.i64 x0, .i64 y0, .i32 k] =>
    some (some (.i64 (st.heap.leafChunkKeyFn x0 y0 k)), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/HashLifeCellStateKt", "toHashLifeCellState", _, [.heapRef addr] =>
    if isInstanceOfCls st.jvmHeap flatStateCls addr then
      match fbGetField? st.jvmHeap addr "offset",
            fbGetField? st.jvmHeap addr "rootNodeId",
            fbGetField? st.jvmHeap addr "arena" with
      | some (.i64 off), some (.i32 rid), some ar =>
        match arenaIdOf? st.jvmHeap ar with
        | some arId =>
          let (hlOff, hlMc) := st.heap.toHashLifeFn arId rid off
          some (some (.ext (.hashLifeState hlOff hlMc)), st.jvmHeap, st.heap)
        | none => none
      | _, _, _ => none
    else none
  | "com/alexvanyo/composelife/model/CellStateKt", "CellState", _, [.heapRef setAddr] =>
    if isInstanceOfCls st.jvmHeap "java/util/HashSet" setAddr then
      match fbGetField? st.jvmHeap setAddr "setId" with
      | some (.i32 id) =>
        some (some (.ext (.cellState (fbGetHashSet st.heap id.toNat) none)), st.jvmHeap, st.heap)
      | _ => none
    else none
  | "com/alexvanyo/composelife/model/CellStateKt", "CellState", _, [.ext (.offsetSet cells szOv)] =>
    some (some (.ext (.cellState cells szOv)), st.jvmHeap, st.heap)
  | "kotlin/TuplesKt", "to", _, [.ext a, .ext b] =>
    some (some (.ext (.pairVal a b)), st.jvmHeap, st.heap)
  | "kotlin/TuplesKt", "to", _, [.ext a, .boxedUInt b] =>
    some (some (.ext (.pairVal a (.boxedUInt b))), st.jvmHeap, st.heap)
  | "java/lang/Long", "numberOfTrailingZeros", "(J)I", [.i64 v] =>
    some (some (.i32 (ctz64 v)), st.jvmHeap, st.heap)
  | "kotlin/collections/CollectionsKt", "toSet", _, [.ext (.offsetSet cells szOv)] =>
    some (some (.ext (.offsetSet cells szOv)), st.jvmHeap, st.heap)
  | _, _, _, _ => none

private theorem fbInvokeStatic_getCellPop (st : FBState) (arr : Array UInt64) (idx : UInt32) :
    fbInvokeStatic st "kotlin/ULongArray" "get-s-VKNKU" "([JI)J" [.ext (.cellPopArr arr), .i32 idx] =
      (fbULongArrayGet arr idx).map (fun v => (some (.i64 v), st.jvmHeap, st.heap)) := rfl

private def fbHasNextCursor (st : FBState) (addr : Nat) :
    Option (Option FBVal × Jvm.JvmHeap FlatBridgeExt × FlatBridgeHeap) :=
  if isInstanceOfCls st.jvmHeap cursorCls addr then
    match fbGetField? st.jvmHeap addr "mask" with
    | some (.i64 m) =>
      if m != 0 then
        some (some (.i32 1), st.jvmHeap, st.heap)
      else
        match fbGetField? st.jvmHeap addr "stack", fbGetField? st.jvmHeap addr "expectedCount" with
        | some (.ext (.cursorStack true _)), some .null =>
          some (some (.i32 0), st.jvmHeap, st.heap)
        | some (.ext (.cursorStack true _)), some (.boxedULong exp)
        | some (.ext (.cursorStack true _)), some (.ext (.boxedULong exp)) =>
          match fbGetField? st.jvmHeap addr "count" with
          | some (.i64 cnt) =>
            if cnt == exp then some (some (.i32 0), st.jvmHeap, st.heap) else none
          | _ => none
        | _, _ => none
    | _ => none
  else none

def fbHooks : Jvm.JvmHooks FlatBridgeExt FlatBridgeHeap :=
  mkSimpleHooks
    (isSubtypeOf := fbIsSubtype)
    (instanceOfExt := fun e cls =>
      match e, cls with
      | .level4 _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$Level4Node"
      | .level4 _ _ _ _, "com/alexvanyo/composelife/model/MacroCell"
      | .cellNode _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$CellNode"
      | .cellNode _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell"
      | .macroCell _, "com/alexvanyo/composelife/model/MacroCell"
      | .leafFrame _ _ _, "com/alexvanyo/composelife/algorithm/CellFrame$Leaf"
      | .leafFrame _ _ _, "com/alexvanyo/composelife/algorithm/CellFrame"
      | .boxedOffset _, "androidx/compose/ui/unit/IntOffset"
      | .boxedInt _, "java/lang/Integer"
      | .boxedInt _, "java/lang/Number"
      | .boxedUInt _, "kotlin/UInt"
      | .boxedULong _, "kotlin/ULong"
      | .pairVal _ _, "kotlin/Pair"
      | .offsetSet _ _, "java/lang/Iterable"
      | .offsetSet _ _, "java/util/Collection"
      | .offsetSet _ _, "java/util/Set"
      | .cellState _ _, "com/alexvanyo/composelife/model/CellState" => true
      | _, _ => false)
    (checkCastExt := fun cls e =>
      match e, cls with
      | .level4 _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$Level4Node"
      | .level4 _ _ _ _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
      | .cellNode _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$CellNode"
      | .cellNode _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
      | .macroCell _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
      | .leafFrame _ _ _, "com/alexvanyo/composelife/algorithm/CellFrame$Leaf"
      | .leafFrame _ _ _, "com/alexvanyo/composelife/algorithm/CellFrame" => some (.ext e)
      | .boxedOffset _, "androidx/compose/ui/unit/IntOffset" => some (.ext e)
      | .boxedInt _, "java/lang/Integer"
      | .boxedInt _, "java/lang/Number" => some (.ext e)
      | .boxedUInt _, "kotlin/UInt" => some (.ext e)
      | .boxedULong _, "kotlin/ULong" => some (.ext e)
      | .pairVal _ _, "kotlin/Pair" => some (.ext e)
      | .offsetSet _ _, "java/lang/Iterable"
      | .offsetSet _ _, "java/util/Collection"
      | .offsetSet _ _, "java/util/Set" => some (.ext e)
      | .cellState _ _, "com/alexvanyo/composelife/model/CellState" => some (.ext e)
      | _, _ => none)
    (beqRefExt := fbBeqRefExt)
    (invokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "initEmptyNodes", [ar] =>
        match arenaIdOf? st.jvmHeap ar with
        | some arId =>
          some (none, st.jvmHeap, { st.heap with initEmptyCalledFor := arId :: st.heap.initEmptyCalledFor })
        | none => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getL4Count-pVg5ArA", [ar] =>
        match ar with
        | .heapRef addr =>
          if isInstanceOfCls st.jvmHeap arenaCls addr then
            match fbGetField? st.jvmHeap addr "l4Count" with
            | some (.i32 v) => some (some (.i32 v), st.jvmHeap, st.heap)
            | _ => some (some (.i32 (st.heap.l4CountOf addr)), st.jvmHeap, st.heap)
          else none
        | .ext (.arena arId) => some (some (.i32 (st.heap.l4CountOf arId)), st.jvmHeap, st.heap)
        | _ => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellCount-pVg5ArA", [ar] =>
        match ar with
        | .heapRef addr =>
          if isInstanceOfCls st.jvmHeap arenaCls addr then
            match fbGetField? st.jvmHeap addr "cellCount" with
            | some (.i32 v) => some (some (.i32 v), st.jvmHeap, st.heap)
            | _ => some (some (.i32 (st.heap.cellCountOf addr)), st.jvmHeap, st.heap)
          else none
        | .ext (.arena arId) => some (some (.i32 (st.heap.cellCountOf arId)), st.jvmHeap, st.heap)
        | _ => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellLevel-TcUX1vc", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap arenaCls addr then
          (fbGetField? st.jvmHeap addr "cellLevel").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellNw--hP7Qyg", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap arenaCls addr then
          (fbGetField? st.jvmHeap addr "cellNw").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellNe--hP7Qyg", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap arenaCls addr then
          (fbGetField? st.jvmHeap addr "cellNe").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellSw--hP7Qyg", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap arenaCls addr then
          (fbGetField? st.jvmHeap addr "cellSw").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellSe--hP7Qyg", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap arenaCls addr then
          (fbGetField? st.jvmHeap addr "cellSe").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getL4Nw-Y2RjT0g", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap arenaCls addr then
          (fbGetField? st.jvmHeap addr "l4Nw").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getL4Ne-Y2RjT0g", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap arenaCls addr then
          (fbGetField? st.jvmHeap addr "l4Ne").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getL4Sw-Y2RjT0g", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap arenaCls addr then
          (fbGetField? st.jvmHeap addr "l4Sw").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getL4Se-Y2RjT0g", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap arenaCls addr then
          (fbGetField? st.jvmHeap addr "l4Se").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getRemapL4--hP7Qyg", [ar] =>
        match arenaIdOf? st.jvmHeap ar with
        | some arId =>
          let (arrAddr, jh') := st.jvmHeap.alloc (.intArray (Array.replicate (st.heap.remapL4SizeOf arId).toNat 0))
          some (some (.heapRef arrAddr), jh', st.heap)
        | none => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "setRemapL4--ajY-9A", [ar, .heapRef arrAddr] =>
        match arenaIdOf? st.jvmHeap ar, st.jvmHeap.get? arrAddr with
        | some arId, some (.intArray arr) =>
          some (none, st.jvmHeap,
            { st.heap with remapL4SizeOf := fbUpdateArenaU32 st.heap.remapL4SizeOf arId (UInt32.ofNat arr.size) })
        | _, _ => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getRemapCell--hP7Qyg", [ar] =>
        match arenaIdOf? st.jvmHeap ar with
        | some arId =>
          let (arrAddr, jh') := st.jvmHeap.alloc (.intArray (Array.replicate (st.heap.remapCellSizeOf arId).toNat 0))
          some (some (.heapRef arrAddr), jh', st.heap)
        | none => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "setRemapCell--ajY-9A", [ar, .heapRef arrAddr] =>
        match arenaIdOf? st.jvmHeap ar, st.jvmHeap.get? arrAddr with
        | some arId, some (.intArray arr) =>
          some (none, st.jvmHeap,
            { st.heap with remapCellSizeOf := fbUpdateArenaU32 st.heap.remapCellSizeOf arId (UInt32.ofNat arr.size) })
        | _, _ => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellPop-Y2RjT0g", [ar] =>
        match ar with
        | .heapRef addr =>
          if isInstanceOfCls st.jvmHeap arenaCls addr then
            match fbGetField? st.jvmHeap addr "cellPop" with
            | some v => some (some v, st.jvmHeap, st.heap)
            | none => some (some (.ext (.cellPopArr st.heap.cellPop)), st.jvmHeap, st.heap)
          else none
        | .ext (.arena _) => some (some (.ext (.cellPopArr st.heap.cellPop)), st.jvmHeap, st.heap)
        | _ => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getOverflow-w2LRezQ", [ar] =>
        match arenaIdOf? st.jvmHeap ar with
        | some arId => some (some (.i32 (st.heap.overflowOf arId)), st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "rootFitsInIntRange-OzbTU-A",
          [ar, .i32 rid, .i32 ox, .i32 oy] =>
        match arenaIdOf? st.jvmHeap ar with
        | some arId =>
          some (some (.i32 (if st.heap.rootFitsFn arId rid ox oy then 1 else 0)), st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellCursorStart-OzbTU-A",
          [ar, .i32 rid, .i32 ox, .i32 oy] =>
        match arenaIdOf? st.jvmHeap ar with
        | some arId =>
          let (done, cid) := st.heap.cellCursorStartFn arId rid ox oy
          some (some (.ext (.cursorStack done cid)), st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "containsCell-OzbTU-A",
          [ar, .i32 rid, .i64 rx, .i64 ry] =>
        match arenaIdOf? st.jvmHeap ar with
        | some arId =>
          some (some (.i32 (if st.heap.containsCellFn arId rid rx ry then 1 else 0)), st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "importLevel4Root-ULHMgLU",
          [ar, .i32 ox, .i32 oy, .i64 nw, .i64 ne, .i64 sw, .i64 se] =>
        match arenaIdOf? st.jvmHeap ar with
        | some arId =>
          let (x, y, rid) := st.heap.importLevel4Fn arId ox oy nw ne sw se
          some (some (.ext (.pairVal (.boxedInt x) (.pairVal (.boxedInt y) (.boxedUInt rid)))), st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "importMacroCellNode-9bvu2Wk",
          [ar, mcVal, .i32 nwId, .i32 neId, .i32 swId, .i32 seId] =>
        match arenaIdOf? st.jvmHeap ar, macroCellExtOf? mcVal with
        | some arId, some mc =>
          some (some (.i32 (st.heap.importNodeFn arId mc nwId neId swId seId)), st.jvmHeap, st.heap)
        | _, _ => none
      | "com/alexvanyo/composelife/algorithm/CellFrame$Leaf", "getBits-s-VKNKU", [.ext (.leafFrame bits _ _)] =>
        some (some (.i64 bits), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/CellFrame$Leaf", "getX0", [.ext (.leafFrame _ x0 _)] =>
        some (some (.i64 x0), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/CellFrame$Leaf", "getY0", [.ext (.leafFrame _ _ y0)] =>
        some (some (.i64 y0), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/CellFrame$Leaf", "getBits-s-VKNKU", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap cellFrameLeafCls addr then
          (fbGetField? st.jvmHeap addr "bits").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/CellFrame$Leaf", "getX0", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap cellFrameLeafCls addr then
          (fbGetField? st.jvmHeap addr "x0").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/CellFrame$Leaf", "getY0", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap cellFrameLeafCls addr then
          (fbGetField? st.jvmHeap addr "y0").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/CellFrame$Node", "getId-pVg5ArA", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap cellFrameNodeCls addr then
          (fbGetField? st.jvmHeap addr "id").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/CellFrame$Node", "getX0", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap cellFrameNodeCls addr then
          (fbGetField? st.jvmHeap addr "x0").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/CellFrame$Node", "getY0", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap cellFrameNodeCls addr then
          (fbGetField? st.jvmHeap addr "y0").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/CellFrame$Node", "getFuel-pVg5ArA", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap cellFrameNodeCls addr then
          (fbGetField? st.jvmHeap addr "fuel").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/CellFrame$L4", "getId-pVg5ArA", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap cellFrameL4Cls addr then
          (fbGetField? st.jvmHeap addr "id").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/CellFrame$L4", "getX0", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap cellFrameL4Cls addr then
          (fbGetField? st.jvmHeap addr "x0").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/algorithm/CellFrame$L4", "getY0", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap cellFrameL4Cls addr then
          (fbGetField? st.jvmHeap addr "y0").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/model/AllCellsIterator", "getStack", [.heapRef addr]
      | "com/alexvanyo/composelife/model/WindowCellsIterator", "getStack", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap cursorCls addr then
          (fbGetField? st.jvmHeap addr "stack").map (fun v => (some v, st.jvmHeap, st.heap))
        else none
      | "com/alexvanyo/composelife/model/AllCellsIterator", "setStack", [.heapRef addr, v]
      | "com/alexvanyo/composelife/model/WindowCellsIterator", "setStack", [.heapRef addr, v] =>
        if isInstanceOfCls st.jvmHeap cursorCls addr then
          (fbSetField st.jvmHeap addr "stack" v).map (fun jh' => (none, jh', st.heap))
        else none
      | "com/alexvanyo/composelife/model/AllCellsIterator", "setMask-VKZWuLQ", [.heapRef addr, .i64 v]
      | "com/alexvanyo/composelife/model/WindowCellsIterator", "setMask-VKZWuLQ", [.heapRef addr, .i64 v] =>
        if isInstanceOfCls st.jvmHeap cursorCls addr then
          (fbSetField st.jvmHeap addr "mask" (.i64 v)).map (fun jh' => (none, jh', st.heap))
        else none
      | "com/alexvanyo/composelife/model/AllCellsIterator", "setX0", [.heapRef addr, .i64 v]
      | "com/alexvanyo/composelife/model/WindowCellsIterator", "setX0", [.heapRef addr, .i64 v] =>
        if isInstanceOfCls st.jvmHeap cursorCls addr then
          (fbSetField st.jvmHeap addr "x0" (.i64 v)).map (fun jh' => (none, jh', st.heap))
        else none
      | "com/alexvanyo/composelife/model/AllCellsIterator", "setY0", [.heapRef addr, .i64 v]
      | "com/alexvanyo/composelife/model/WindowCellsIterator", "setY0", [.heapRef addr, .i64 v] =>
        if isInstanceOfCls st.jvmHeap cursorCls addr then
          (fbSetField st.jvmHeap addr "y0" (.i64 v)).map (fun jh' => (none, jh', st.heap))
        else none
      | "com/alexvanyo/composelife/model/CellState", "getAliveCells", [.ext (.cellState cells szOv)] =>
        some (some (.ext (.offsetSet cells szOv)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "getAliveCells", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap flatStateCls addr then
          match fbGetField? st.jvmHeap addr "aliveCells" with
          | some v => some (some v, st.jvmHeap, st.heap)
          | none => none
        else none
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "fitsInIntRange$ComposeLife_algorithm",
          [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap flatStateCls addr then
          match fbGetField? st.jvmHeap addr "offset",
                fbGetField? st.jvmHeap addr "rootNodeId",
                fbGetField? st.jvmHeap addr "arena" with
          | some (.i64 off), some (.i32 rid), some ar =>
            match arenaIdOf? st.jvmHeap ar with
            | some arId =>
              let ox := unpackIntOffsetX off
              let oy := unpackIntOffsetY off
              let rf := st.heap.rootFitsFn arId rid ox oy
              let (d, cid) := st.heap.cellCursorStartFn arId rid ox oy
              let px := st.heap.emitsPastXFn arId d cid
              let py := st.heap.emitsPastYFn arId d cid
              some (some (.i32 (if fitsInIntRangeModel rf px py then 1 else 0)), st.jvmHeap, st.heap)
            | none => none
          | _, _, _ => none
        else none
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getMacroCell", [.ext (.hashLifeState _ mc)] =>
        some (some (.ext mc), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getOffset-nOcc-ac", [.ext (.hashLifeState off _)] =>
        some (some (.i64 off), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "withCell-ar5cAso",
          [.ext (.hashLifeState off mc), .i64 cell, .i32 alive] =>
        some (some (.ext (.cellState (st.heap.withCellFn off mc cell (alive != 0)) none)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getNw-s-VKNKU", [.ext (.level4 nw _ _ _)] =>
        some (some (.i64 nw), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getNe-s-VKNKU", [.ext (.level4 _ ne _ _)] =>
        some (some (.i64 ne), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getSw-s-VKNKU", [.ext (.level4 _ _ sw _)] =>
        some (some (.i64 sw), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getSe-s-VKNKU", [.ext (.level4 _ _ _ se)] =>
        some (some (.i64 se), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getNw", [.ext (.cellNode _ nw _ _ _)] =>
        some (some (.ext (.macroCell nw)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getNe", [.ext (.cellNode _ _ ne _ _)] =>
        some (some (.ext (.macroCell ne)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getSw", [.ext (.cellNode _ _ _ sw _)] =>
        some (some (.ext (.macroCell sw)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getSe", [.ext (.cellNode _ _ _ _ se)] =>
        some (some (.ext (.macroCell se)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "hashCode", [.ext (.macroCell id)] =>
        some (some (.i32 (UInt32.ofNat id)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellCursorIterator", "step", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls fields) =>
          if objCls == cursorCls || fbIsSubtype objCls cursorCls then
            let nextId := match (fields.find? (fun (f, _) => f == "stack")).map Prod.snd with
              | some (.ext (.cursorStack _ id)) => id + 1
              | _ => 1
            let (m, x0, y0, done, restSteps) := match st.heap.cursorSteps with
              | (m, x0, y0, done) :: rest => (m, x0, y0, done, rest)
              | [] => (0, 0, 0, true, [])
            let kept := fields.filter (fun (f, _) =>
              f != "mask" && f != "x0" && f != "y0" && f != "stack")
            let fields' :=
              ("stack", .ext (.cursorStack done nextId)) ::
              ("y0", .i64 y0) :: ("x0", .i64 x0) :: ("mask", .i64 m) :: kept
            some (none, st.jvmHeap.set addr (.instance objCls fields'), { st.heap with cursorSteps := restSteps })
          else none
        | _ => none
      | "com/alexvanyo/composelife/model/CellCursorIterator", "hasNext", [.heapRef addr] =>
        fbHasNextCursor st addr
      | "com/alexvanyo/composelife/model/CellCursorIterator", "next-nOcc-ac", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap cursorCls addr then
          some (some (.i64 st.heap.nextResult), st.jvmHeap, st.heap)
        else none
      | "androidx/compose/ui/unit/IntOffset", "unbox-impl", [.ext (.boxedOffset packed)] =>
        some (some (.i64 packed), st.jvmHeap, st.heap)
      | "kotlin/Pair", "component1", [.ext (.pairVal a _)] =>
        some (some (.ext a), st.jvmHeap, st.heap)
      | "kotlin/Pair", "component2", [.ext (.pairVal _ b)] =>
        some (some (.ext b), st.jvmHeap, st.heap)
      | "java/lang/Number", "intValue", [.ext (.boxedInt v)]
      | "java/lang/Integer", "intValue", [.ext (.boxedInt v)]
      | "java/lang/Integer", "intValue", [.boxedInt v] =>
        some (some (.i32 v), st.jvmHeap, st.heap)
      | "kotlin/UInt", "unbox-impl", [.ext (.boxedUInt v)] =>
        some (some (.i32 v), st.jvmHeap, st.heap)
      | "kotlin/ULong", "unbox-impl", [.ext (.boxedULong v)] =>
        some (some (.i64 v), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (invokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "java/util/Set", "size", [.ext (.offsetSet cells szOv)] =>
        let sz := match szOv with | some s => s | none => UInt32.ofNat cells.length
        some (some (.i32 sz), st.jvmHeap, st.heap)
      | "java/lang/Iterable", "iterator", [.ext (.offsetSet cells _)] =>
        let id := st.heap.nextIterId
        let hp' := { st.heap with
          iters := (id, cells.map (fun p => .ext (.boxedOffset p))) :: st.heap.iters
          nextIterId := id + 1 }
        some (some (.ext (.iterRef id)), st.jvmHeap, hp')
      | "java/util/Iterator", "hasNext", [.ext (.iterRef id)] =>
        some (some (.i32 (if (fbGetIter st.heap id).isEmpty then 0 else 1)), st.jvmHeap, st.heap)
      | "java/util/Iterator", "next", [.ext (.iterRef id)] =>
        match fbGetIter st.heap id with
        | x :: rest => some (some x, st.jvmHeap, fbSetIter st.heap id rest)
        | [] => none
      | "java/util/Collection", "add", [.heapRef addr, .ext (.boxedOffset p)] =>
        if isInstanceOfCls st.jvmHeap "java/util/HashSet" addr then
          match fbGetField? st.jvmHeap addr "setId" with
          | some (.i32 id) =>
            let cur := fbGetHashSet st.heap id.toNat
            let added := !cur.contains p
            let next := if added then cur ++ [p] else cur
            some (some (.i32 (if added then 1 else 0)), st.jvmHeap, fbSetHashSet st.heap id.toNat next)
          | _ => none
        else none
      | "java/util/Map", "get", [.heapRef mapAddr, .heapRef keyAddr] =>
        if isInstanceOfCls st.jvmHeap "java/util/Map" mapAddr && isInstanceOfCls st.jvmHeap idKeyCls keyAddr then
          match fbGetField? st.jvmHeap keyAddr "node" with
          | some mcVal =>
            match macroCellExtOf? mcVal >>= fbIdentityMacroCell? with
            | some mc =>
              match fbMemoGetChecked? st.heap mapAddr mc with
              | some (some id) => some (some (.ext (.boxedUInt id)), st.jvmHeap, st.heap)
              | some none => some (some .null, st.jvmHeap, st.heap)
              | none => none
            | none => none
          | none => none
        else none
      | "java/util/Map", "put", [.heapRef mapAddr, .heapRef keyAddr, val] =>
        if isInstanceOfCls st.jvmHeap "java/util/Map" mapAddr && isInstanceOfCls st.jvmHeap idKeyCls keyAddr then
          match fbGetField? st.jvmHeap keyAddr "node" with
          | some mcVal =>
            match macroCellExtOf? mcVal >>= fbIdentityMacroCell?, val with
            | some mc, .boxedUInt id | some mc, .ext (.boxedUInt id) =>
              match fbMemoPutChecked? st.heap mapAddr mc id with
              | some (prev, hp') =>
                let ret : FBVal := match prev with | some pid => .ext (.boxedUInt pid) | none => .null
                some (some ret, st.jvmHeap, hp')
              | none => none
            | _, _ => none
          | none => none
        else none
      | _, _, _ => none)
    (invokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/model/CellState", "<init>", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap "com/alexvanyo/composelife/model/CellState" addr then
          some (none, st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "<init>",
          [.heapRef addr,
           .heapRef l4Nw, .heapRef l4Ne, .heapRef l4Sw, .heapRef l4Se, .heapRef l4StepRes,
           .heapRef l4HasRes, .heapRef l4Buckets, .heapRef l4Next,
           .i32 l4Count, .i32 l4Mask,
           .heapRef cellNw, .heapRef cellNe, .heapRef cellSw, .heapRef cellSe,
           .heapRef cellLevel, .heapRef cellPop,
           .heapRef cellStepRes, .heapRef cellBuckets, .heapRef cellNext,
           .i32 cellCount, .i32 cellMask,
           .heapRef remapL4, .heapRef remapCell,
           .i32 overflow, .null] =>
        if isInstanceOfCls st.jvmHeap arenaCls addr &&
           isLongArrayRef st.jvmHeap l4Nw && isLongArrayRef st.jvmHeap l4Ne &&
           isLongArrayRef st.jvmHeap l4Sw && isLongArrayRef st.jvmHeap l4Se &&
           isLongArrayRef st.jvmHeap l4StepRes && isByteArrayRef st.jvmHeap l4HasRes &&
           isIntArrayRef st.jvmHeap l4Buckets && isIntArrayRef st.jvmHeap l4Next &&
           isIntArrayRef st.jvmHeap cellNw && isIntArrayRef st.jvmHeap cellNe &&
           isIntArrayRef st.jvmHeap cellSw && isIntArrayRef st.jvmHeap cellSe &&
           isByteArrayRef st.jvmHeap cellLevel && isLongArrayRef st.jvmHeap cellPop &&
           isIntArrayRef st.jvmHeap cellStepRes && isIntArrayRef st.jvmHeap cellBuckets &&
           isIntArrayRef st.jvmHeap cellNext && isIntArrayRef st.jvmHeap remapL4 &&
           isIntArrayRef st.jvmHeap remapCell then
          let fields := arenaInitFields
            l4Nw l4Ne l4Sw l4Se l4StepRes l4HasRes l4Buckets l4Next l4Count l4Mask
            cellNw cellNe cellSw cellSe cellLevel cellPop cellStepRes cellBuckets cellNext
            cellCount cellMask remapL4 remapCell overflow
          let jh' := st.jvmHeap.set addr (.instance arenaCls fields)
          some (none, jh', st.heap)
        else none
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "<init>",
          [.heapRef addr, .i64 off, .i32 rid, ar, .null]
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "<init>",
          [.heapRef addr, .i64 off, .i32 rid, ar] =>
        if isInstanceOfCls st.jvmHeap flatStateCls addr && isArenaVal st.jvmHeap ar then
          match fbArenaCellPop? st.jvmHeap st.heap ar >>= fun popArr => fbULongArrayGet popArr rid with
          | some pop =>
            let jh' := st.jvmHeap.set addr
              (.instance flatStateCls
                [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", ar), ("population", .i64 pop)])
            some (none, jh', st.heap)
          | none => none
        else none
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "containsOffset--gyyYBs",
          [.heapRef addr, .i64 elem] =>
        if isInstanceOfCls st.jvmHeap flatStateCls addr then
          some (some (.i32 (if st.heap.containsOffsetFn addr elem then 1 else 0)), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState$aliveCells$1", "<init>",
          [.heapRef addr, .heapRef ownerAddr] =>
        if isInstanceOfCls st.jvmHeap flatAliveCls addr && isInstanceOfCls st.jvmHeap flatStateCls ownerAddr then
          let jh' := st.jvmHeap.set addr (.instance flatAliveCls [("this$0", .heapRef ownerAddr)])
          some (none, jh', st.heap)
        else none
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState$getAliveCellsInWindow-buPXSGY$$inlined$Iterable$1",
          "<init>", [.heapRef addr, .heapRef ownerAddr, .ext (.intRect l t r b)] =>
        if isInstanceOfCls st.jvmHeap flatWinCls addr && isInstanceOfCls st.jvmHeap flatStateCls ownerAddr then
          let jh' := st.jvmHeap.set addr
            (.instance flatWinCls [("this$0", .heapRef ownerAddr), ("$cellWindow$inlined", .ext (.intRect l t r b))])
          some (none, jh', st.heap)
        else none
      | "com/alexvanyo/composelife/model/HashLifeCellState", "<init>",
          [.heapRef addr, .i64 off, mc, .null] =>
        if isInstanceOfCls st.jvmHeap hlStateCls addr && isMacroCellVal mc then
          let jh' := st.jvmHeap.set addr (.instance hlStateCls [("offset", .i64 off), ("macroCell", mc)])
          some (none, jh', st.heap)
        else none
      | "com/alexvanyo/composelife/model/CellCursorIterator", "<init>", [.heapRef addr, stk, exp]
      | "com/alexvanyo/composelife/model/CellCursorIterator", "<init>", [.heapRef addr, stk, exp, .null] =>
        let stkOk := match stk with | .ext (.cursorStack _ _) | .heapRef _ | .null => true | _ => false
        let expOk := match exp with | .null | .boxedULong _ | .ext (.boxedULong _) => true | _ => false
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if (objCls == cursorCls || fbIsSubtype objCls cursorCls) && stkOk && expOk then
            let jh' := st.jvmHeap.set addr (.instance objCls [("stack", stk), ("expectedCount", exp)])
            some (none, jh', st.heap)
          else none
        | _ => none
      | "com/alexvanyo/composelife/model/AllCellsIterator", "<init>", [.heapRef addr, ar, stk, .i64 exp] =>
        if isInstanceOfCls st.jvmHeap allIterCls addr && isArenaVal st.jvmHeap ar then
          let jh' := st.jvmHeap.set addr (.instance allIterCls
            [("arena", ar), ("stack", stk), ("expectedCount", .boxedULong exp)])
          some (none, jh', st.heap)
        else none
      | "com/alexvanyo/composelife/model/WindowCellsIterator", "<init>", [.heapRef addr, ar, stk, win] =>
        if isInstanceOfCls st.jvmHeap winIterCls addr && isArenaVal st.jvmHeap ar then
          let jh' := st.jvmHeap.set addr (.instance winIterCls
            [("arena", ar), ("stack", stk), ("expectedCount", .null), ("cellWindow", win)])
          some (none, jh', st.heap)
        else none
      | "com/alexvanyo/composelife/algorithm/CellFrame$Node", "<init>",
          [.heapRef addr, .i32 id, .i64 x0, .i64 y0, .i32 fuel, .null] =>
        (fbInitInstance st.jvmHeap addr cellFrameNodeCls
          [("id", .i32 id), ("x0", .i64 x0), ("y0", .i64 y0), ("fuel", .i32 fuel)]).map
          (fun jh' => (none, jh', st.heap))
      | "com/alexvanyo/composelife/algorithm/CellFrame$L4", "<init>",
          [.heapRef addr, .i32 id, .i64 x0, .i64 y0, .null] =>
        (fbInitInstance st.jvmHeap addr cellFrameL4Cls
          [("id", .i32 id), ("x0", .i64 x0), ("y0", .i64 y0)]).map
          (fun jh' => (none, jh', st.heap))
      | "com/alexvanyo/composelife/algorithm/CellFrame$Leaf", "<init>",
          [.heapRef addr, .i64 bits, .i64 x0, .i64 y0, .null] =>
        (fbInitInstance st.jvmHeap addr cellFrameLeafCls
          [("bits", .i64 bits), ("x0", .i64 x0), ("y0", .i64 y0)]).map
          (fun jh' => (none, jh', st.heap))
      | "java/util/NoSuchElementException", "<init>", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap "java/util/NoSuchElementException" addr then
          some (none, st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/model/IdentityKey", "<init>", [.heapRef addr, node] =>
        if isInstanceOfCls st.jvmHeap idKeyCls addr && isMacroCellVal node then
          let jh' := st.jvmHeap.set addr (.instance idKeyCls [("node", node)])
          some (none, jh', st.heap)
        else none
      | "java/util/LinkedHashMap", "<init>", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap "java/util/LinkedHashMap" addr then
          let jh' := st.jvmHeap.set addr (.instance "java/util/LinkedHashMap" [])
          let hp' := { st.heap with memoMaps := st.heap.memoMaps.filter (fun p => p.1 != addr) }
          some (none, jh', hp')
        else none
      | "java/util/HashSet", "<init>", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap "java/util/HashSet" addr then
          let id := st.heap.nextHashSetId
          let hp' := { st.heap with hashSets := (id, []) :: st.heap.hashSets, nextHashSetId := id + 1 }
          let jh' := st.jvmHeap.set addr (.instance "java/util/HashSet" [("setId", .i32 (UInt32.ofNat id))])
          some (none, jh', hp')
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "<init>", [.heapRef addr, .str _] =>
        if isInstanceOfCls st.jvmHeap arenaExCls addr then
          some (none, st.jvmHeap, st.heap)
        else none
      | _, _, _ => none)
    (invokeStatic := fbInvokeStatic)
    (getStatic := fun st cls field _ =>
      match cls, field with
      | "kotlin/Unit", "INSTANCE" => some .unit
      | _, _ => st.jvmHeap.getStatic? cls field)
    (formatConcatArgExt := fun _ _ v =>
      match v with
      | .ext (.offsetSet cells _) => some (formatOffsetSet cells)
      | _ => none)

private theorem fb_runRes_nonbranch {fuel : Nat} {prog : List Jvm.JvmInstr} {st st' : FBState}
    {instr : Jvm.JvmInstr} (hget : prog[st.pc]? = some instr) (hnbr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr fbHooks instr st = Sum.inl (some st')) :
    Jvm.runJvmRes fbHooks (fuel + 1) prog st = Jvm.runJvmRes fbHooks fuel prog st' := by
  rw [Jvm.runJvmRes_nonbranch fbHooks fuel prog st instr hget hnbr, hstep]

private theorem mkSimpleHooks_stepInvokeVirtual_single {Ext Heap : Type}
    {isSubtypeOf : String → String → Bool}
    {instanceOfExt : Ext → String → Bool}
    {checkCastExt : String → Ext → Option (Jvm.JvmVal Ext)}
    {beqRefExt : Ext → Ext → Option Bool}
    {getStatic : Jvm.JvmState Ext Heap → String → String → String → Option (Jvm.JvmVal Ext)}
    {invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic :
      Jvm.JvmState Ext Heap → String → String → String → List (Jvm.JvmVal Ext) →
        Option (Option (Jvm.JvmVal Ext) × Jvm.JvmHeap Ext × Heap)}
    {formatConcatArgExt : Jvm.JvmHeap Ext → Heap → Jvm.JvmVal Ext → Option String}
    (st : Jvm.JvmState Ext Heap) (cls method desc : String) (v ret : Jvm.JvmVal Ext)
    (jh' : Jvm.JvmHeap Ext) (hp' : Heap)
    (hstk : st.stack = [v])
    (hdesc : countDescArgs desc = 0)
    (hinv : invokeVirtual st cls method desc [v] = some (some ret, jh', hp')) :
    (mkSimpleHooks isSubtypeOf instanceOfExt checkCastExt beqRefExt getStatic
      invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt).stepInvokeVirtual
      st cls method desc =
    Sum.inl (some { st with pc := st.pc + 1, stack := [ret], jvmHeap := jh', heap := hp' }) := by
  dsimp only [mkSimpleHooks]
  have hpop : popArgs (countDescArgs desc + 1) st.stack = some ([v], []) := by
    rw [hstk, hdesc]; rfl
  rw [hpop]
  dsimp only
  rw [hinv]

private theorem mkSimpleHooks_stepInvokeInterface_two {Ext Heap : Type}
    {isSubtypeOf : String → String → Bool}
    {instanceOfExt : Ext → String → Bool}
    {checkCastExt : String → Ext → Option (Jvm.JvmVal Ext)}
    {beqRefExt : Ext → Ext → Option Bool}
    {getStatic : Jvm.JvmState Ext Heap → String → String → String → Option (Jvm.JvmVal Ext)}
    {invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic :
      Jvm.JvmState Ext Heap → String → String → String → List (Jvm.JvmVal Ext) →
        Option (Option (Jvm.JvmVal Ext) × Jvm.JvmHeap Ext × Heap)}
    {formatConcatArgExt : Jvm.JvmHeap Ext → Heap → Jvm.JvmVal Ext → Option String}
    (st : Jvm.JvmState Ext Heap) (cls method desc : String) (v0 v1 ret : Jvm.JvmVal Ext)
    (jh' : Jvm.JvmHeap Ext) (hp' : Heap)
    (hstk : st.stack = [v1, v0])
    (hdesc : countDescArgs desc = 1)
    (hinv : invokeInterface st cls method desc [v0, v1] = some (some ret, jh', hp')) :
    (mkSimpleHooks isSubtypeOf instanceOfExt checkCastExt beqRefExt getStatic
      invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt).stepInvokeInterface
      st cls method desc =
    Sum.inl (some { st with pc := st.pc + 1, stack := [ret], jvmHeap := jh', heap := hp' }) := by
  dsimp only [mkSimpleHooks]
  have hpop : popArgs (countDescArgs desc + 1) st.stack = some ([v0, v1], []) := by
    rw [hstk, hdesc]; rfl
  rw [hpop]
  dsimp only
  rw [hinv]

private theorem mkSimpleHooks_stepInvokeSpecial_void {Ext Heap : Type}
    {isSubtypeOf : String → String → Bool}
    {instanceOfExt : Ext → String → Bool}
    {checkCastExt : String → Ext → Option (Jvm.JvmVal Ext)}
    {beqRefExt : Ext → Ext → Option Bool}
    {getStatic : Jvm.JvmState Ext Heap → String → String → String → Option (Jvm.JvmVal Ext)}
    {invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic :
      Jvm.JvmState Ext Heap → String → String → String → List (Jvm.JvmVal Ext) →
        Option (Option (Jvm.JvmVal Ext) × Jvm.JvmHeap Ext × Heap)}
    {formatConcatArgExt : Jvm.JvmHeap Ext → Heap → Jvm.JvmVal Ext → Option String}
    (st : Jvm.JvmState Ext Heap) (cls method desc : String) (args rest : List (Jvm.JvmVal Ext))
    (jh' : Jvm.JvmHeap Ext) (hp' : Heap)
    (hpop : popArgs (countDescArgs desc + 1) st.stack = some (args, rest))
    (hinv : invokeSpecial st cls method desc args = some (none, jh', hp')) :
    (mkSimpleHooks isSubtypeOf instanceOfExt checkCastExt beqRefExt getStatic
      invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt).stepInvokeSpecial
      st cls method desc =
    Sum.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' }) := by
  dsimp only [mkSimpleHooks]
  rw [hpop]
  dsimp only
  rw [hinv]

private theorem stepInvokeVirtual_cursorHasNext (st : FBState) (addr : Nat)
    (ret : FBVal) (jh' : Jvm.JvmHeap FlatBridgeExt) (hp' : FlatBridgeHeap)
    (hstk : st.stack = [.heapRef addr])
    (hres : fbHasNextCursor st addr = some (some ret, jh', hp')) :
    Jvm.stepInvokeVirtualGeneric fbHooks st
      "com/alexvanyo/composelife/model/CellCursorIterator" "hasNext" "()Z" =
    Sum.inl (some { st with pc := st.pc + 1, stack := [ret], jvmHeap := jh', heap := hp' }) := by
  have hgen :
      Jvm.stepInvokeVirtualGeneric fbHooks st
        "com/alexvanyo/composelife/model/CellCursorIterator" "hasNext" "()Z" =
      fbHooks.stepInvokeVirtual st
        "com/alexvanyo/composelife/model/CellCursorIterator" "hasNext" "()Z" := rfl
  rw [hgen]
  exact mkSimpleHooks_stepInvokeVirtual_single st
    "com/alexvanyo/composelife/model/CellCursorIterator" "hasNext" "()Z"
    (.heapRef addr) ret jh' hp' hstk rfl hres

private theorem fb_run_nonbranch {fuel : Nat} {prog : List Jvm.JvmInstr} {st st' : FBState}
    {instr : Jvm.JvmInstr} (hget : prog[st.pc]? = some instr) (hnbr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr fbHooks instr st = Sum.inl (some st')) :
    Jvm.runJvm fbHooks (fuel + 1) prog st = Jvm.runJvm fbHooks fuel prog st' := by
  rw [Jvm.runJvm_nonbranch fbHooks fuel prog st instr hget hnbr, hstep]

theorem fb_step_aload {pc slot : Nat} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} {v : FBVal} (hv : locs slot = v) :
    Jvm.stepInstr fbHooks (.aload slot) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
  cases hv; rfl

theorem fb_step_iload {pc slot : Nat} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} {v : FBVal} (hv : locs slot = v) :
    Jvm.stepInstr fbHooks (.iload slot) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
  cases hv; rfl

theorem fb_step_lload {pc slot : Nat} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} {v : FBVal} (hv : locs slot = v) :
    Jvm.stepInstr fbHooks (.lload slot) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
  cases hv; rfl

theorem fb_iteZero (v : FBVal) (t e : Option FBVal) :
    fbHooks.iteZero? v t e =
      match fbHooks.isZero? v with | some true => t | some false => e | none => none := by
  change (match v.asI32? with | some iv => Jvm.defaultIteVal (iv == 0) t e | none => none) =
    match v.asI32?.map (· == 0) with | some true => t | some false => e | none => none
  cases v.asI32? with
  | none => rfl
  | some iv => dsimp only [Option.map]; rw [Jvm.defaultIteVal_eq_if]; cases (iv == 0) <;> rfl

theorem fb_iteNonZero (v : FBVal) (t e : Option FBVal) :
    fbHooks.iteNonZero? v t e =
      match fbHooks.isZero? v with | some true => e | some false => t | none => none := by
  change (match v.asI32? with | some iv => Jvm.defaultIteVal (iv != 0) t e | none => none) =
    match v.asI32?.map (· == 0) with | some true => e | some false => t | none => none
  cases v.asI32? with
  | none => rfl
  | some iv => dsimp only [Option.map]; rw [Jvm.defaultIteVal_eq_if]; cases h0 : (iv == 0) <;> simp [bne, h0]

private theorem fb_runJvm_eq_runJvmRes (fuel : Nat) (prog : List Jvm.JvmInstr) (st : FBState) :
    Jvm.runJvm fbHooks fuel prog st = (Jvm.runJvmRes fbHooks fuel prog st).map Prod.fst :=
  Jvm.runJvm_eq_runJvmRes fbHooks
    fb_iteZero
    (fun v t e => by
      dsimp only [fbHooks, mkSimpleHooks]
      cases v.asI32? with
      | none => rfl
      | some x => cases h0 : (x == 0) <;> simp [Jvm.defaultIteVal, h0] <;> split <;> rfl)
    fuel prog st

private theorem fb_run_ifeq_zero {fuel target : Nat} {prog : List Jvm.JvmInstr} {st : FBState}
    {v : FBVal} {rest : List FBVal}
    (hget : prog[st.pc]? = some (.ifeq target)) (hstk : st.stack = v :: rest)
    (hz : fbHooks.isZero? v = some true) :
    Jvm.runJvm fbHooks (fuel + 1) prog st =
      Jvm.runJvm fbHooks fuel prog { st with pc := target, stack := rest } := by
  rw [Jvm.runJvm, hget, hstk]; dsimp only; rw [fb_iteZero, hz]

private theorem fb_run_ifeq_nonzero {fuel target : Nat} {prog : List Jvm.JvmInstr} {st : FBState}
    {v : FBVal} {rest : List FBVal}
    (hget : prog[st.pc]? = some (.ifeq target)) (hstk : st.stack = v :: rest)
    (hnz : fbHooks.isZero? v = some false) :
    Jvm.runJvm fbHooks (fuel + 1) prog st =
      Jvm.runJvm fbHooks fuel prog { st with pc := st.pc + 1, stack := rest } := by
  rw [Jvm.runJvm, hget, hstk]; dsimp only; rw [fb_iteZero, hnz]

/-- Exact 21-instruction pattern of each `UIntArray(cap) { -1 }` fill loop in `createFlatArena`. -/
private def fbFillLoopInstrs (p s0 s1 s2 : Nat) : List Jvm.JvmInstr :=
  [ .iload 4, .iload 1, .if_icmpge (p + 21),
    .iload 4, .istore 6, .aload 5, .iload 6, .iload 6, .istore 7, .istore s1, .astore s0,
    .iconst 0, .istore 8, .iconst 4294967295, .istore s2,
    .aload s0, .iload s1, .iload s2, .iastore, .iinc 4 1, .goto p ]

private theorem fb_u32_slt_zero_of_lt (n : Nat) (hn : n < 2 ^ 31) :
    (UInt32.ofNat n).toBitVec.slt 0#32 = false := by
  rw [BitVec.slt_eq_decide]
  have h0 : (0#32).toInt = 0 := rfl
  have hn' : (UInt32.ofNat n).toBitVec.toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hto : (UInt32.ofNat n).toBitVec.toNat = n := by
      change n % 4294967296 = n; omega
    rw [hto]
    split
    · rfl
    · omega
  rw [h0, hn']; exact decide_eq_false (by omega)

private theorem fb_u32_sle_of_lt (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (hab : a < b) :
    (UInt32.ofNat b).toBitVec.sle (UInt32.ofNat a).toBitVec = false := by
  rw [BitVec.sle_eq_decide]
  have ha' : (UInt32.ofNat a).toBitVec.toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hto : (UInt32.ofNat a).toBitVec.toNat = a := by change a % 4294967296 = a; omega
    rw [hto]
    split
    · rfl
    · omega
  have hb' : (UInt32.ofNat b).toBitVec.toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hto : (UInt32.ofNat b).toBitVec.toNat = b := by change b % 4294967296 = b; omega
    rw [hto]
    split
    · rfl
    · omega
  rw [ha', hb']; exact decide_eq_false (by omega)

private theorem fb_fast_step {f pc : Nat} {prog : List Jvm.JvmInstr}
    {instr : Jvm.JvmInstr} {rest : List Jvm.JvmInstr}
    {stk stk' : List FBVal} {ls ls' : Nat → FBVal}
    {jh jh' : Jvm.JvmHeap FlatBridgeExt} {hp hp' : FlatBridgeHeap}
    (hnb : Jvm.isBranchInstr instr = false)
    (hno : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r'))
    (hstep : Jvm.stepInstr fbHooks instr ⟨pc, stk, ls, jh, hp⟩ = Sum.inl (some ⟨pc + 1, stk', ls', jh', hp'⟩)) :
    Jvm.runJvmResFast fbHooks (f + 1) prog pc (instr :: rest) ⟨pc, stk, ls, jh, hp⟩ =
    Jvm.runJvmResFast fbHooks f prog (pc + 1) rest ⟨pc + 1, stk', ls', jh', hp'⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch fbHooks f prog pc instr rest ⟨pc, stk, ls, jh, hp⟩ hnb hno]
  rw [hstep]
  simp only [↓reduceIte]

private theorem fb_fast_iload {f pc slot : Nat} {prog rest : List Jvm.JvmInstr}
    {v : FBVal} {stk : List FBVal} {ls : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hv : ls slot = v) :
    Jvm.runJvmResFast fbHooks (f + 1) prog pc (.iload slot :: rest) ⟨pc, stk, ls, jh, hp⟩ =
    Jvm.runJvmResFast fbHooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, ls, jh, hp⟩ :=
  fb_fast_step rfl (by simp) (fb_step_iload hv)

private theorem fb_fast_aload {f pc slot : Nat} {prog rest : List Jvm.JvmInstr}
    {v : FBVal} {stk : List FBVal} {ls : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hv : ls slot = v) :
    Jvm.runJvmResFast fbHooks (f + 1) prog pc (.aload slot :: rest) ⟨pc, stk, ls, jh, hp⟩ =
    Jvm.runJvmResFast fbHooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, ls, jh, hp⟩ :=
  fb_fast_step rfl (by simp) (fb_step_aload hv)

private theorem fb_fill_loop_fast (prog : List Jvm.JvmInstr) (p s0 s1 s2 : Nat)
    (tail : List Jvm.JvmInstr)
    (hslice : prog.drop p = fbFillLoopInstrs p s0 s1 s2 ++ tail)
    (hs0 : s0 > 8)
    (hs1 : s1 > 8 ∧ s1 ≠ s0)
    (hs2 : s2 > 8 ∧ s2 ≠ s0 ∧ s2 ≠ s1) :
    ∀ (k cap : Nat), k ≤ cap → cap < 2 ^ 31 →
      ∀ (arrAddr : Nat) (arr : Array UInt32) (locs : Nat → FBVal)
        (jh : Jvm.JvmHeap FlatBridgeExt) (hp : FlatBridgeHeap),
        arr.size = cap →
        jh.get? arrAddr = some (.intArray arr) →
        locs 1 = .i32 (UInt32.ofNat cap) →
        locs 4 = .i32 (UInt32.ofNat (cap - k)) →
        locs 5 = .heapRef arrAddr →
        ∃ locs' arr',
          arr'.size = cap ∧
          (∀ slot, slot ≠ 4 → slot ≠ 6 → slot ≠ 7 → slot ≠ 8 → slot ≠ s0 → slot ≠ s1 → slot ≠ s2 →
            locs' slot = locs slot) ∧
          (∀ f, Jvm.runJvmResFast fbHooks (21 * k + 3 + f) prog p (prog.drop p) ⟨p, [], locs, jh, hp⟩ =
            Jvm.runJvmResFast fbHooks f prog (p + 21) (prog.drop (p + 21)) ⟨p + 21, [], locs', jh.set arrAddr (.intArray arr'), hp⟩)
  | 0, cap, _, _, arrAddr, arr, locs, jh, hp, hsize, hget, h1, h4, _ => by
    refine ⟨locs, arr, hsize, fun _ _ _ _ _ _ _ _ => rfl, fun f => ?_⟩
    have hsetId : jh.set arrAddr (.intArray arr) = jh := by
      cases jh with | mk objs statics =>
      simp only [Jvm.JvmHeap.get?] at hget
      have hlt : arrAddr < objs.size := by
        cases hdec : decide (arrAddr < objs.size) with
        | true => exact of_decide_eq_true hdec
        | false =>
          have hge : objs.size ≤ arrAddr := Nat.le_of_not_lt (of_decide_eq_false hdec)
          simp [Array.getElem?_eq_none hge] at hget
      rw [Array.getElem?_eq_getElem hlt] at hget
      injection hget with hobj
      simp only [Jvm.JvmHeap.set, hlt, ↓reduceDIte]
      congr 1
      apply Array.ext
      · simp
      · intro i hi1 hi2
        by_cases heq : i = arrAddr
        · subst heq; rw [Array.getElem_set_self]; exact hobj.symm
        · exact Array.getElem_set_ne hlt hi2 (Ne.symm heq)
    rw [hsetId, hslice, fbFillLoopInstrs]
    dsimp only [List.cons_append, List.nil_append]
    rw [show 21 * 0 + 3 + f = (f + 1) + 2 by omega]
    rw [fb_fast_iload h4, fb_fast_iload h1]
    rw [Jvm.runJvmResFast_at_branch_cons fbHooks f prog _ (.if_icmpge (p + 21)) _ _ rfl]
    dsimp only [Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, Nat.sub_zero]
    have hsle : (UInt32.ofNat cap).toBitVec.sle (UInt32.ofNat cap).toBitVec = true := by
      rw [BitVec.sle_eq_decide]; exact decide_eq_true (Int.le_refl _)
    rw [hsle]; rfl
  | k + 1, cap, hk, hcap, arrAddr, arr, locs, jh, hp, hsize, hget, h1, h4, h5 => by
    let idxNat := cap - (k + 1)
    let idx := UInt32.ofNat idxNat
    have hidxLt : idxNat < cap := by omega
    have hidxToNat : idx.toNat = idxNat := by change idxNat % 4294967296 = idxNat; omega
    have hidxSlt0 : idx.toBitVec.slt 0#32 = false := fb_u32_slt_zero_of_lt idxNat (by omega)
    have hsleF : (UInt32.ofNat cap).toBitVec.sle idx.toBitVec = false :=
      fb_u32_sle_of_lt idxNat cap (by omega) hcap hidxLt
    have hinc : idx + 1 = UInt32.ofNat (cap - k) := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (idxNat % 4294967296 + 1) % 4294967296 = (cap - k) % 4294967296; omega
    have hidxArr : idx.toNat < arr.size := by omega
    let arr1 := arr.set idx.toNat 4294967295 hidxArr
    let jh1 := jh.set arrAddr (.intArray arr1)
    let lsMid := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      locs 6 (.i32 idx)) 7 (.i32 idx)) s1 (.i32 idx)) s0 (.heapRef arrAddr))
      8 (.i32 0)) s2 (.i32 4294967295)
    let locs1 := Jvm.setLocal lsMid 4 (.i32 (UInt32.ofNat (cap - k)))
    have hstep1 : ∀ g,
        Jvm.runJvmResFast fbHooks (g + 21) prog p (prog.drop p) ⟨p, [], locs, jh, hp⟩ =
        Jvm.runJvmResFast fbHooks g prog p (prog.drop p) ⟨p, [], locs1, jh1, hp⟩ := by
      intro g
      conv => lhs; rw [hslice, fbFillLoopInstrs]; dsimp only [List.cons_append, List.nil_append]
      rw [fb_fast_iload h4, fb_fast_iload h1]
      rw [Jvm.runJvmResFast_at_branch_cons fbHooks (g + 18) prog _ (.if_icmpge (p + 21)) _ _ rfl]
      dsimp only [Jvm.isBranchInstr, Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
      rw [hsleF]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [fb_fast_iload h4]
      rw [fb_fast_step rfl (by simp) rfl]
      rw [fb_fast_aload (v := .heapRef arrAddr) (by simp [Jvm.setLocal, h5])]
      rw [fb_fast_iload (v := .i32 idx) (by simp [Jvm.setLocal, idx, idxNat])]
      rw [fb_fast_iload (v := .i32 idx) (by simp [Jvm.setLocal, idx, idxNat])]
      rw [fb_fast_step rfl (by simp) rfl]
      rw [fb_fast_step rfl (by simp) rfl]
      rw [fb_fast_step rfl (by simp) rfl]
      rw [fb_fast_step rfl (by simp) rfl]
      rw [fb_fast_step rfl (by simp) rfl]
      rw [fb_fast_step rfl (by simp) rfl]
      rw [fb_fast_step rfl (by simp) rfl]
      rw [fb_fast_aload (v := .heapRef arrAddr) (by simp [Jvm.setLocal, show s0 ≠ s2 by omega, show s0 ≠ 8 by omega])]
      rw [fb_fast_iload (v := .i32 idx) (by simp [Jvm.setLocal, show s1 ≠ s2 by omega, show s1 ≠ 8 by omega, show s1 ≠ s0 by omega])]
      rw [fb_fast_iload (v := .i32 4294967295) (by simp [Jvm.setLocal])]
      have hiastore : ∀ (pc' : Nat),
          Jvm.stepInstr fbHooks .iastore
            ⟨pc', [.i32 4294967295, .i32 idx, .heapRef arrAddr], lsMid, jh, hp⟩ =
          Sum.inl (some ⟨pc' + 1, [], lsMid, jh1, hp⟩) := fun pc' => by
        have hgen : ∀ (hk : Jvm.JvmHooks FlatBridgeExt FlatBridgeHeap),
            Jvm.stepInstr hk .iastore
              ⟨pc', [.i32 4294967295, .i32 idx, .heapRef arrAddr], lsMid, jh, hp⟩ =
            Sum.inl (some ⟨pc' + 1, [], lsMid, jh1, hp⟩) := by
          intro hk
          conv => lhs; whnf
          rw [hidxSlt0]
          conv => lhs; whnf
          rw [hget]
          change (if h : idx.toNat < arr.size then
              Sum.inl (some (Jvm.JvmState.mk (pc' + 1) [] lsMid (jh.set arrAddr (.intArray (arr.set idx.toNat 4294967295 h))) hp))
            else Sum.inr none) = _
          simp only [hidxArr, ↓reduceDIte]
          rfl
        exact hgen fbHooks
      rw [fb_fast_step rfl (by simp) (hiastore _)]
      have hiinc : ∀ (pc' : Nat),
          Jvm.stepInstr fbHooks (.iinc 4 1) ⟨pc', [], lsMid, jh1, hp⟩ =
          Sum.inl (some ⟨pc' + 1, [], locs1, jh1, hp⟩) := fun pc' => by
        have hl4' : lsMid 4 = .i32 idx := by
          simp [lsMid, Jvm.setLocal, show (4 : Nat) ≠ s2 by omega, show (4 : Nat) ≠ s0 by omega,
            show (4 : Nat) ≠ s1 by omega, h4, idx, idxNat]
        change (match (lsMid 4).asI32? with
          | some v => Sum.inl (some (Jvm.JvmState.mk (pc' + 1) [] (Jvm.setLocal lsMid 4 (.i32 (v + Int32.toUInt32 1))) jh1 hp))
          | none => Sum.inr none) = _
        rw [hl4']; dsimp only [Jvm.JvmVal.asI32?]
        have h1u : Int32.toUInt32 1 = 1 := rfl
        rw [h1u, hinc]
      rw [fb_fast_step rfl (by simp) (hiinc _)]
      rw [Jvm.runJvmResFast_at_branch_cons fbHooks g prog _ (.goto p) _ _ rfl]
      rfl
    have hget1 : jh1.get? arrAddr = some (.intArray arr1) := by
      cases jh with | mk objs statics =>
      simp only [Jvm.JvmHeap.get?] at hget
      have hlt : arrAddr < objs.size := by
        cases hdec : decide (arrAddr < objs.size) with
        | true => exact of_decide_eq_true hdec
        | false =>
          have hge : objs.size ≤ arrAddr := Nat.le_of_not_lt (of_decide_eq_false hdec)
          simp [Array.getElem?_eq_none hge] at hget
      simp [jh1, Jvm.JvmHeap.set, Jvm.JvmHeap.get?, hlt]
    have hsetSet : ∀ a, jh1.set arrAddr (.intArray a) = jh.set arrAddr (.intArray a) := by
      intro a
      cases jh with | mk objs statics =>
      simp only [Jvm.JvmHeap.get?] at hget
      have hlt : arrAddr < objs.size := by
        cases hdec : decide (arrAddr < objs.size) with
        | true => exact of_decide_eq_true hdec
        | false =>
          have hge : objs.size ≤ arrAddr := Nat.le_of_not_lt (of_decide_eq_false hdec)
          simp [Array.getElem?_eq_none hge] at hget
      simp only [jh1, Jvm.JvmHeap.set, hlt, ↓reduceDIte, Array.size_set]
      congr 1
      apply Array.ext
      · simp
      · intro i hi1 hi2
        by_cases heq : i = arrAddr
        · subst heq; simp
        · rw [Array.getElem_set_ne (by simp [hlt]) (by simpa using hi2) (Ne.symm heq)]
          rw [Array.getElem_set_ne hlt (by simpa using hi2) (Ne.symm heq)]
          rw [Array.getElem_set_ne hlt (by simpa using hi2) (Ne.symm heq)]
    obtain ⟨locs', arr', hsz', hpres', hrun'⟩ :=
      fb_fill_loop_fast prog p s0 s1 s2 tail hslice hs0 hs1 hs2 k cap (by omega) hcap arrAddr arr1 locs1 jh1 hp
        (by simp [arr1, hsize]) hget1
        (by simp [locs1, lsMid, Jvm.setLocal, show (1 : Nat) ≠ s2 by omega, show (1 : Nat) ≠ s0 by omega, show (1 : Nat) ≠ s1 by omega, h1])
        (by simp [locs1, Jvm.setLocal])
        (by simp [locs1, lsMid, Jvm.setLocal, show (5 : Nat) ≠ s2 by omega, show (5 : Nat) ≠ s0 by omega, show (5 : Nat) ≠ s1 by omega, h5])
    refine ⟨locs', arr', hsz', fun slot h4' h6' h7' h8' hs0' hs1' hs2' => ?_, fun f => ?_⟩
    · rw [hpres' slot h4' h6' h7' h8' hs0' hs1' hs2']
      simp [locs1, lsMid, Jvm.setLocal, h4', h6', h7', h8', hs0', hs1', hs2']
    · rw [show 21 * (k + 1) + 3 + f = (21 * k + 3 + f) + 21 by omega, hstep1, hrun', hsetSet]

private theorem fb_step_new_uintArray {pc : Nat} {v : UInt32} {stk : List FBVal} {ls : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} (hnonneg : v.toBitVec.slt 0#32 = false) :
    Jvm.stepInstr fbHooks (.invokestatic "kotlin/UIntArray" "constructor-impl" "(I)[I")
      ⟨pc, .i32 v :: stk, ls, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, .heapRef (jh.alloc (.intArray (Array.replicate v.toNat 0))).1 :: stk,
      ls, (jh.alloc (.intArray (Array.replicate v.toNat 0))).2, hp⟩) := by
  change (if v.toBitVec.slt 0#32 then Sum.inr none else
    let (addr, jh') := jh.alloc (.intArray (Array.replicate v.toNat 0))
    Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.heapRef addr :: stk) ls jh' hp))) = _
  rw [hnonneg]; rfl

private theorem fb_step_new_ubyteArray {pc : Nat} {v : UInt32} {stk : List FBVal} {ls : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} (hnonneg : v.toBitVec.slt 0#32 = false) :
    Jvm.stepInstr fbHooks (.invokestatic "kotlin/UByteArray" "constructor-impl" "(I)[B")
      ⟨pc, .i32 v :: stk, ls, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, .heapRef (jh.alloc (.byteArray (Array.replicate v.toNat 0))).1 :: stk,
      ls, (jh.alloc (.byteArray (Array.replicate v.toNat 0))).2, hp⟩) := by
  change (if v.toBitVec.slt 0#32 then Sum.inr none else
    let (addr, jh') := jh.alloc (.byteArray (Array.replicate v.toNat 0))
    Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.heapRef addr :: stk) ls jh' hp))) = _
  rw [hnonneg]; rfl

private theorem fb_step_new_intArray {pc : Nat} {v : UInt32} {stk : List FBVal} {ls : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} (hnonneg : v.toBitVec.slt 0#32 = false) :
    Jvm.stepInstr fbHooks (.newarray "int")
      ⟨pc, .i32 v :: stk, ls, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, .heapRef (jh.alloc (.intArray (Array.replicate v.toNat 0))).1 :: stk,
      ls, (jh.alloc (.intArray (Array.replicate v.toNat 0))).2, hp⟩) := by
  change (if v.toBitVec.slt 0#32 then Sum.inr none else
    let (addr, jh') := jh.alloc (.intArray (Array.replicate v.toNat 0))
    Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.heapRef addr :: stk) ls jh' hp))) = _
  rw [hnonneg]; rfl

private theorem fb_step_new_ulongArray {pc : Nat} {v : UInt32} {stk : List FBVal} {ls : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} (hnonneg : v.toBitVec.slt 0#32 = false) :
    Jvm.stepInstr fbHooks (.invokestatic "kotlin/ULongArray" "constructor-impl" "(I)[J")
      ⟨pc, .i32 v :: stk, ls, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, .heapRef (jh.alloc (.longArray (Array.replicate v.toNat 0))).1 :: stk,
      ls, (jh.alloc (.longArray (Array.replicate v.toNat 0))).2, hp⟩) := by
  change fbHooks.stepInvokeStatic ⟨pc, .i32 v :: stk, ls, jh, hp⟩
    "kotlin/ULongArray" "constructor-impl" "(I)[J" = _
  unfold fbHooks
  apply mkSimpleHooks_stepInvokeStatic_some (args := [.i32 v]) (rest := stk)
    (ret := .heapRef (jh.alloc (.longArray (Array.replicate v.toNat 0))).1)
  · rfl
  · change (if v.toBitVec.slt 0#32 then none else
      let (addr, jh') := jh.alloc (.longArray (Array.replicate v.toNat 0))
      some (some (Jvm.JvmVal.heapRef addr), jh', hp)) = _
    rw [hnonneg]; rfl

private theorem fb_step_getSize_uintArray {pc addr : Nat} {arr : Array UInt32} {stk : List FBVal}
    {ls : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hget : jh.get? addr = some (.intArray arr)) :
    Jvm.stepInstr fbHooks (.invokestatic "kotlin/UIntArray" "getSize-impl" "([I)I")
      ⟨pc, .heapRef addr :: stk, ls, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, .i32 (UInt32.ofNat arr.size) :: stk, ls, jh, hp⟩) := by
  have hgen : ∀ (hk : Jvm.JvmHooks FlatBridgeExt FlatBridgeHeap),
      Jvm.stepInstr hk (.invokestatic "kotlin/UIntArray" "getSize-impl" "([I)I")
        ⟨pc, .heapRef addr :: stk, ls, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i32 (UInt32.ofNat arr.size) :: stk, ls, jh, hp⟩) := by
    intro hk
    conv => lhs; whnf
    rw [hget]
  exact hgen fbHooks

private theorem mkSimpleHooks_stepInvokeVirtual_void {Ext Heap : Type}
    {isSubtypeOf : String → String → Bool}
    {instanceOfExt : Ext → String → Bool}
    {checkCastExt : String → Ext → Option (Jvm.JvmVal Ext)}
    {beqRefExt : Ext → Ext → Option Bool}
    {resolveStatic : Jvm.JvmState Ext Heap → String → String → String → Option (Jvm.JvmVal Ext)}
    {invokeVirtual : Jvm.JvmState Ext Heap → String → String → String → List (Jvm.JvmVal Ext) →
      Option (Option (Jvm.JvmVal Ext) × Jvm.JvmHeap Ext × Heap)}
    {invokeInterface : Jvm.JvmState Ext Heap → String → String → String → List (Jvm.JvmVal Ext) →
      Option (Option (Jvm.JvmVal Ext) × Jvm.JvmHeap Ext × Heap)}
    {invokeSpecial : Jvm.JvmState Ext Heap → String → String → String → List (Jvm.JvmVal Ext) →
      Option (Option (Jvm.JvmVal Ext) × Jvm.JvmHeap Ext × Heap)}
    {invokeStatic : Jvm.JvmState Ext Heap → String → String → String → List (Jvm.JvmVal Ext) →
      Option (Option (Jvm.JvmVal Ext) × Jvm.JvmHeap Ext × Heap)}
    {invokeDynamic : Jvm.JvmState Ext Heap → String → String → String → List (Jvm.JvmVal Ext) →
      Option (Option (Jvm.JvmVal Ext) × Jvm.JvmHeap Ext × Heap)}
    {formatConcatArgExt : Jvm.JvmHeap Ext → Heap → Jvm.JvmVal Ext → Option String}
    {st : Jvm.JvmState Ext Heap} {cls method desc : String}
    {args rest : List (Jvm.JvmVal Ext)} {jh' : Jvm.JvmHeap Ext} {hp' : Heap}
    (hpop : popArgs (countDescArgs desc + 1) st.stack = some (args, rest))
    (hcall : invokeVirtual st cls method desc args = some (none, jh', hp')) :
    (mkSimpleHooks isSubtypeOf instanceOfExt checkCastExt beqRefExt resolveStatic
      invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt).stepInvokeVirtual
        st cls method desc =
      Sum.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' }) := by
  dsimp only [mkSimpleHooks]
  rw [hpop]
  dsimp only
  rw [hcall]

private theorem fb_step_setRemapL4 {pc addr arId : Nat} {arr : Array UInt32} {stk : List FBVal}
    {ls : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hget : jh.get? addr = some (.intArray arr)) :
    Jvm.stepInstr fbHooks
      (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "setRemapL4--ajY-9A" "([I)V")
      ⟨pc, .heapRef addr :: .ext (.arena arId) :: stk, ls, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, stk, ls, jh,
      { hp with remapL4SizeOf := fbUpdateArenaU32 hp.remapL4SizeOf arId (UInt32.ofNat arr.size) }⟩) := by
  change fbHooks.stepInvokeVirtual ⟨pc, .heapRef addr :: .ext (.arena arId) :: stk, ls, jh, hp⟩
    "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "setRemapL4--ajY-9A" "([I)V" = _
  unfold fbHooks
  apply mkSimpleHooks_stepInvokeVirtual_void (args := [.ext (.arena arId), .heapRef addr]) (rest := stk)
  · rfl
  · change (match some arId, jh.get? addr with
      | some id, some (.intArray a) =>
        some (none, jh, { hp with remapL4SizeOf := fbUpdateArenaU32 hp.remapL4SizeOf id (UInt32.ofNat a.size) })
      | _, _ => none) = _
    rw [hget]

private theorem fb_step_setRemapCell {pc addr arId : Nat} {arr : Array UInt32} {stk : List FBVal}
    {ls : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hget : jh.get? addr = some (.intArray arr)) :
    Jvm.stepInstr fbHooks
      (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "setRemapCell--ajY-9A" "([I)V")
      ⟨pc, .heapRef addr :: .ext (.arena arId) :: stk, ls, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, stk, ls, jh,
      { hp with remapCellSizeOf := fbUpdateArenaU32 hp.remapCellSizeOf arId (UInt32.ofNat arr.size) }⟩) := by
  change fbHooks.stepInvokeVirtual ⟨pc, .heapRef addr :: .ext (.arena arId) :: stk, ls, jh, hp⟩
    "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "setRemapCell--ajY-9A" "([I)V" = _
  unfold fbHooks
  apply mkSimpleHooks_stepInvokeVirtual_void (args := [.ext (.arena arId), .heapRef addr]) (rest := stk)
  · rfl
  · change (match some arId, jh.get? addr with
      | some id, some (.intArray a) =>
        some (none, jh, { hp with remapCellSizeOf := fbUpdateArenaU32 hp.remapCellSizeOf id (UInt32.ofNat a.size) })
      | _, _ => none) = _
    rw [hget]

private theorem fb_step_box_uintArray {pc addr : Nat} {arr : Array UInt32} {stk : List FBVal}
    {ls : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hget : jh.get? addr = some (.intArray arr)) :
    Jvm.stepInstr fbHooks (.invokestatic "kotlin/UIntArray" "constructor-impl" "([I)[I")
      ⟨pc, .heapRef addr :: stk, ls, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, .heapRef addr :: stk, ls, jh, hp⟩) := by
  change fbHooks.stepInvokeStatic ⟨pc, .heapRef addr :: stk, ls, jh, hp⟩
    "kotlin/UIntArray" "constructor-impl" "([I)[I" = _
  unfold fbHooks
  apply mkSimpleHooks_stepInvokeStatic_some (args := [.heapRef addr]) (rest := stk) (ret := .heapRef addr)
  · rfl
  · change (if isIntArrayRef jh addr then some (some (Jvm.JvmVal.heapRef addr), jh, hp) else none) = _
    simp [isIntArrayRef, hget]

private theorem fb_step_math_max {pc : Nat} {a b : UInt32} {stk : List FBVal}
    {ls : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks (.invokestatic "java/lang/Math" "max" "(II)I")
      ⟨pc, .i32 b :: .i32 a :: stk, ls, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, .i32 (if a.toBitVec.slt b.toBitVec then b else a) :: stk, ls, jh, hp⟩) := by
  have hgen : ∀ (hk : Jvm.JvmHooks FlatBridgeExt FlatBridgeHeap),
      Jvm.stepInstr hk (.invokestatic "java/lang/Math" "max" "(II)I")
        ⟨pc, .i32 b :: .i32 a :: stk, ls, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i32 (if a.toBitVec.slt b.toBitVec then b else a) :: stk, ls, jh, hp⟩) := fun _ => rfl
  exact hgen fbHooks

private theorem fb_step_initEmptyNodes {pc addr : Nat} {fields : List (String × FBVal)} {stk : List FBVal}
    {ls : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hget : jh.get? addr = some (.instance arenaCls fields)) :
    Jvm.stepInstr fbHooks
      (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "initEmptyNodes" "()V")
      ⟨pc, .heapRef addr :: stk, ls, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, stk, ls, jh, { hp with initEmptyCalledFor := addr :: hp.initEmptyCalledFor }⟩) := by
  change fbHooks.stepInvokeVirtual ⟨pc, .heapRef addr :: stk, ls, jh, hp⟩
    "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "initEmptyNodes" "()V" = _
  unfold fbHooks
  apply mkSimpleHooks_stepInvokeVirtual_void (args := [.heapRef addr]) (rest := stk)
  · rfl
  · change (match arenaIdOf? jh (.heapRef addr) with
      | some arId => some (none, jh, { hp with initEmptyCalledFor := arId :: hp.initEmptyCalledFor })
      | none => none) = _
    simp [arenaIdOf?, isInstanceOfCls, hget]

private theorem fb_arena_init_desc_count :
    countDescArgs
      "([J[J[J[J[J[B[I[III[I[I[I[I[B[J[I[I[III[I[IBLkotlin/jvm/internal/DefaultConstructorMarker;)V" = 25 := by
  decide

private theorem fb_createFlatArena_tail
    (capMinus1 : UInt32)
    (l0 l1 l2 l3 l4 l13 : Array UInt64) (b5 b12 : Array UInt8)
    (a6 a7 a8 a9 a10 a11 a14 a15 a16 a17 a18 : Array UInt32)
    (ls : Nat → FBVal) (extra : Nat) :
    let stk323 : List FBVal :=
      [.heapRef 18, .heapRef 17, .i32 capMinus1, .i32 0,
       .heapRef 16, .heapRef 15, .heapRef 14, .heapRef 13, .heapRef 12, .heapRef 11, .heapRef 10, .heapRef 9,
       .heapRef 8, .i32 capMinus1, .i32 0, .heapRef 7, .heapRef 6, .heapRef 5,
       .heapRef 4, .heapRef 3, .heapRef 2, .heapRef 1, .heapRef 0]
    let jh323 : Jvm.JvmHeap FlatBridgeExt :=
      { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                     .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                     .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                     .byteArray b12, .longArray l13, .intArray a14, .intArray a15,
                     .intArray a16, .intArray a17, .intArray a18] }
    let initFields := arenaInitFields 0 1 2 3 4 5 6 7 0 capMinus1 8 9 10 11 12 13 14 15 16 0 capMinus1 17 18 0
    ∃ endSt,
      Jvm.runJvmResFast fbHooks (extra + 124) FlatHashLifeCellStateKt_createFlatArena_prog
        323 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 323)
        ⟨323, stk323, ls, jh323, {}⟩ = some (.heapRef 19, endSt) ∧
      endSt.heap.initEmptyCalledFor = [19] ∧
      endSt.jvmHeap = { objects := jh323.objects.push (.instance arenaCls initFields) } := by
  dsimp only
  let stk323 : List FBVal :=
    [.heapRef 18, .heapRef 17, .i32 capMinus1, .i32 0,
     .heapRef 16, .heapRef 15, .heapRef 14, .heapRef 13, .heapRef 12, .heapRef 11, .heapRef 10, .heapRef 9,
     .heapRef 8, .i32 capMinus1, .i32 0, .heapRef 7, .heapRef 6, .heapRef 5,
     .heapRef 4, .heapRef 3, .heapRef 2, .heapRef 1, .heapRef 0]
  let jh323 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                   .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                   .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                   .byteArray b12, .longArray l13, .intArray a14, .intArray a15,
                   .intArray a16, .intArray a17, .intArray a18] }
  let initFields := arenaInitFields 0 1 2 3 4 5 6 7 0 capMinus1 8 9 10 11 12 13 14 15 16 0 capMinus1 17 18 0
  let jh377 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := jh323.objects.push (.instance arenaCls []) }
  let jh378 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := jh323.objects.push (.instance arenaCls initFields) }
  have hset19 : jh377.set 19 (.instance arenaCls initFields) = jh378 := rfl
  let ls350 :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal ls
      30 .null) 31 (.i32 0)) 32 (.heapRef 18)) 33 (.heapRef 17)) 34 (.i32 capMinus1))
      35 (.i32 0)) 36 (.heapRef 16)) 37 (.heapRef 15)) 38 (.heapRef 14)) 39 (.heapRef 13))
      40 (.heapRef 12)) 41 (.heapRef 11)) 42 (.heapRef 10)) 43 (.heapRef 9)) 44 (.heapRef 8))
      45 (.i32 capMinus1)) 46 (.i32 0)) 47 (.heapRef 7)) 48 (.heapRef 6)) 49 (.heapRef 5))
      50 (.heapRef 4)) 51 (.heapRef 3)) 52 (.heapRef 2)) 53 (.heapRef 1)) 54 (.heapRef 0)
  let stk377 : List FBVal :=
    .null :: .i32 0 :: .heapRef 18 :: .heapRef 17 :: .i32 capMinus1 :: .i32 0 ::
    .heapRef 16 :: .heapRef 15 :: .heapRef 14 :: .heapRef 13 :: .heapRef 12 ::
    .heapRef 11 :: .heapRef 10 :: .heapRef 9 :: .heapRef 8 :: .i32 capMinus1 ::
    .i32 0 :: .heapRef 7 :: .heapRef 6 :: .heapRef 5 :: .heapRef 4 :: .heapRef 3 ::
    .heapRef 2 :: .heapRef 1 :: .heapRef 0 :: .heapRef 19 :: .heapRef 19 :: []
  have h1 :
      Jvm.runJvmResFast fbHooks (extra + 124) FlatHashLifeCellStateKt_createFlatArena_prog
        323 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 323)
        ⟨323, stk323, ls, jh323, {}⟩ =
      Jvm.runJvmResFast fbHooks (extra + 97) FlatHashLifeCellStateKt_createFlatArena_prog
        350 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 350)
        ⟨350, [], ls350, jh323, {}⟩ := by
    rw [Jvm.runJvmResFast_stepBlockChunk fbHooks 27 (extra + 124)]
    rfl
  have h2 :
      Jvm.runJvmResFast fbHooks (extra + 97) FlatHashLifeCellStateKt_createFlatArena_prog
        350 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 350)
        ⟨350, [], ls350, jh323, {}⟩ =
      Jvm.runJvmResFast fbHooks (extra + 70) FlatHashLifeCellStateKt_createFlatArena_prog
        377 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 377)
        ⟨377, stk377, ls350, jh377, {}⟩ := by
    rw [Jvm.runJvmResFast_stepBlockChunk fbHooks 27 (extra + 97)]
    rfl
  have hInitStep :
      Jvm.stepInstr fbHooks
        (.invokespecial "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "<init>"
          "([J[J[J[J[J[B[I[III[I[I[I[I[B[J[I[I[III[I[IBLkotlin/jvm/internal/DefaultConstructorMarker;)V")
        ⟨377, stk377, ls350, jh377, {}⟩ =
      Sum.inl (some ⟨378, [.heapRef 19], ls350, jh378, {}⟩) := by
    rw [← hset19]
    change fbHooks.stepInvokeSpecial ⟨377, stk377, ls350, jh377, {}⟩
      "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "<init>"
      "([J[J[J[J[J[B[I[III[I[I[I[I[B[J[I[I[III[I[IBLkotlin/jvm/internal/DefaultConstructorMarker;)V" = _
    unfold fbHooks
    apply mkSimpleHooks_stepInvokeSpecial_void
      (args := [.heapRef 19, .heapRef 0, .heapRef 1, .heapRef 2, .heapRef 3, .heapRef 4,
                .heapRef 5, .heapRef 6, .heapRef 7, .i32 0, .i32 capMinus1,
                .heapRef 8, .heapRef 9, .heapRef 10, .heapRef 11, .heapRef 12, .heapRef 13,
                .heapRef 14, .heapRef 15, .heapRef 16, .i32 0, .i32 capMinus1,
                .heapRef 17, .heapRef 18, .i32 0, .null])
      (rest := [.heapRef 19])
    · rw [fb_arena_init_desc_count]; rfl
    · rfl
  have h3 :
      Jvm.runJvmResFast fbHooks (extra + 70) FlatHashLifeCellStateKt_createFlatArena_prog
        377 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 377)
        ⟨377, stk377, ls350, jh377, {}⟩ =
      some (.heapRef 19,
        ⟨382, [.heapRef 19], Jvm.setLocal ls350 3 (.heapRef 19),
         jh378, { initEmptyCalledFor := [19] }⟩) := by
    conv => lhs; arg 5; whnf
    rw [fb_fast_step rfl (by simp) hInitStep]
    rw [fb_fast_step rfl (by simp) rfl]
    dsimp only
    rw [fb_fast_aload (v := .heapRef 19) (by simp [Jvm.setLocal])]
    rw [fb_fast_step rfl (by simp) (fb_step_initEmptyNodes (pc := 380) (addr := 19) (fields := initFields) (hget := rfl))]
    rw [fb_fast_aload (v := .heapRef 19) (by simp [Jvm.setLocal])]
    rfl
  exact ⟨_, h1.trans (h2.trans h3), rfl, rfl⟩

private theorem fb_cfa_0_32 (pow : UInt32) (hpow : pow.toNat < 30) (f : Nat) :
    let capNat : Nat := 2 ^ pow.toNat
    let st0 := initFBState [(0, .i32 pow)]
    let zeroL := Array.replicate capNat (0 : UInt64)
    let zeroB := Array.replicate capNat (0 : UInt8)
    let zeroI := Array.replicate capNat (0 : UInt32)
    let jh32 : Jvm.JvmHeap FlatBridgeExt :=
      { objects := #[.longArray zeroL, .longArray zeroL, .longArray zeroL, .longArray zeroL,
                     .longArray zeroL, .byteArray zeroB, .intArray zeroI] }
    let locs32 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
        1 (.i32 (UInt32.ofNat capNat))) 2 (.i32 (UInt32.ofNat capNat - 1)))
        14 (.heapRef 5)) 13 (.heapRef 4)) 12 (.heapRef 3)) 11 (.heapRef 2)) 10 (.heapRef 1))
        9 (.heapRef 0)) 4 (.i32 0)) 5 (.heapRef 6)
    Jvm.runJvmResFast fbHooks (f + 32) FlatHashLifeCellStateKt_createFlatArena_prog
      0 FlatHashLifeCellStateKt_createFlatArena_prog st0 =
    Jvm.runJvmResFast fbHooks f FlatHashLifeCellStateKt_createFlatArena_prog
      32 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 32) ⟨32, [], locs32, jh32, {}⟩ := by
  dsimp only
  let capNat : Nat := 2 ^ pow.toNat
  have hcapLt : capNat < 2 ^ 30 := Nat.pow_lt_pow_right (by omega) hpow
  have hcapLt31 : capNat < 2 ^ 31 := by omega
  have hcapEq : ((1 : UInt32) <<< (pow &&& 31)) = UInt32.ofNat capNat := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hand : (pow &&& 31).toNat = pow.toNat := by
      rw [UInt32.toNat_and]
      have h31 : (31 : UInt32).toNat = 2 ^ 5 - 1 := rfl
      rw [h31, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    change ((1 : UInt32).toBitVec <<< ((pow &&& 31).toNat % 32)).toNat = capNat % 4294967296
    rw [hand, Nat.mod_eq_of_lt (by omega), BitVec.toNat_shiftLeft]
    have h1 : (1 : UInt32).toBitVec.toNat = 1 := rfl
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
  have hcapSlt0 : (UInt32.ofNat capNat).toBitVec.slt 0#32 = false := fb_u32_slt_zero_of_lt capNat hcapLt31
  have hcapToNat : (UInt32.ofNat capNat).toNat = capNat :=
    Nat.mod_eq_of_lt (by omega : capNat < 4294967296)
  let st0 := initFBState [(0, .i32 pow)]
  let zeroL := Array.replicate capNat (0 : UInt64)
  let zeroB := Array.replicate capNat (0 : UInt8)
  let zeroI := Array.replicate capNat (0 : UInt32)
  have h0_3 :
      Jvm.runJvmResFast fbHooks (f + 32) FlatHashLifeCellStateKt_createFlatArena_prog
        0 FlatHashLifeCellStateKt_createFlatArena_prog st0 =
      Jvm.runJvmResFast fbHooks (f + 29) FlatHashLifeCellStateKt_createFlatArena_prog
        3 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 3)
        ⟨3, [.i32 (UInt32.ofNat capNat)], st0.locals, {}, {}⟩ := by
    rw [Jvm.runJvmResFast_stepBlockChunk fbHooks 3 (f + 32)]
    change Jvm.runJvmResFast fbHooks (f + 29) FlatHashLifeCellStateKt_createFlatArena_prog
        3 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 3)
        ⟨3, [.i32 ((1 : UInt32) <<< (pow &&& 31))], st0.locals, {}, {}⟩ = _
    rw [hcapEq]
  rw [h0_3]
  have h3_10 :
      Jvm.runJvmResFast fbHooks (f + 29) FlatHashLifeCellStateKt_createFlatArena_prog
        3 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 3)
        ⟨3, [.i32 (UInt32.ofNat capNat)], st0.locals, {}, {}⟩ =
      Jvm.runJvmResFast fbHooks (f + 22) FlatHashLifeCellStateKt_createFlatArena_prog
        10 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 10)
        ⟨10, [.i32 (UInt32.ofNat capNat)],
          Jvm.setLocal (Jvm.setLocal st0.locals 1 (.i32 (UInt32.ofNat capNat))) 2 (.i32 (UInt32.ofNat capNat - 1)),
          {}, {}⟩ := by
    rw [Jvm.runJvmResFast_stepBlockChunk fbHooks 7 (f + 29)]
    rfl
  rw [h3_10]
  have hULongAlloc : ∀ (pc : Nat) (stk : List FBVal) (ls : Nat → FBVal) (jh : Jvm.JvmHeap FlatBridgeExt),
      Jvm.stepInstr fbHooks (.invokestatic "kotlin/ULongArray" "constructor-impl" "(I)[J")
        ⟨pc, .i32 (UInt32.ofNat capNat) :: stk, ls, jh, {}⟩ =
      Sum.inl (some ⟨pc + 1, .heapRef (jh.alloc (.longArray zeroL)).1 :: stk, ls,
        (jh.alloc (.longArray zeroL)).2, {}⟩) := fun pc stk ls jh => by
    simpa [hcapToNat, zeroL] using fb_step_new_ulongArray (pc := pc) (stk := stk) (ls := ls) (jh := jh) (hp := {}) hcapSlt0
  have hUByteAlloc : ∀ (pc : Nat) (stk : List FBVal) (ls : Nat → FBVal) (jh : Jvm.JvmHeap FlatBridgeExt),
      Jvm.stepInstr fbHooks (.invokestatic "kotlin/UByteArray" "constructor-impl" "(I)[B")
        ⟨pc, .i32 (UInt32.ofNat capNat) :: stk, ls, jh, {}⟩ =
      Sum.inl (some ⟨pc + 1, .heapRef (jh.alloc (.byteArray zeroB)).1 :: stk, ls,
        (jh.alloc (.byteArray zeroB)).2, {}⟩) := fun pc stk ls jh => by
    simpa [hcapToNat, zeroB] using fb_step_new_ubyteArray (pc := pc) (stk := stk) (ls := ls) (jh := jh) (hp := {}) hcapSlt0
  have hNewIntArr : ∀ (pc : Nat) (stk : List FBVal) (ls : Nat → FBVal) (jh : Jvm.JvmHeap FlatBridgeExt),
      Jvm.stepInstr fbHooks (.newarray "int")
        ⟨pc, .i32 (UInt32.ofNat capNat) :: stk, ls, jh, {}⟩ =
      Sum.inl (some ⟨pc + 1, .heapRef (jh.alloc (.intArray zeroI)).1 :: stk, ls,
        (jh.alloc (.intArray zeroI)).2, {}⟩) := fun pc stk ls jh => by
    simpa [hcapToNat, zeroI] using fb_step_new_intArray (pc := pc) (stk := stk) (ls := ls) (jh := jh) (hp := {}) hcapSlt0
  conv => lhs; arg 5; whnf
  rw [fb_fast_step rfl (by simp) (hULongAlloc _ _ _ _)]
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) rfl]
  rw [fb_fast_step rfl (by simp) (hULongAlloc _ _ _ _)]
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) rfl]
  rw [fb_fast_step rfl (by simp) (hULongAlloc _ _ _ _)]
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) rfl]
  rw [fb_fast_step rfl (by simp) (hULongAlloc _ _ _ _)]
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) rfl]
  rw [fb_fast_step rfl (by simp) (hULongAlloc _ _ _ _)]
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) rfl]
  rw [fb_fast_step rfl (by simp) (hUByteAlloc _ _ _ _)]
  have h21_30 :
      Jvm.runJvmResFast fbHooks (f + 11) FlatHashLifeCellStateKt_createFlatArena_prog
        21 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 21)
        ⟨21, [.heapRef 5, .heapRef 4, .heapRef 3, .heapRef 2, .heapRef 1, .heapRef 0],
          Jvm.setLocal (Jvm.setLocal st0.locals 1 (.i32 (UInt32.ofNat capNat))) 2 (.i32 (UInt32.ofNat capNat - 1)),
          { objects := #[.longArray zeroL, .longArray zeroL, .longArray zeroL, .longArray zeroL,
                         .longArray zeroL, .byteArray zeroB] }, {}⟩ =
      Jvm.runJvmResFast fbHooks (f + 2) FlatHashLifeCellStateKt_createFlatArena_prog
        30 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 30)
        ⟨30, [.i32 (UInt32.ofNat capNat)],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
              1 (.i32 (UInt32.ofNat capNat))) 2 (.i32 (UInt32.ofNat capNat - 1)))
              14 (.heapRef 5)) 13 (.heapRef 4)) 12 (.heapRef 3)) 11 (.heapRef 2)) 10 (.heapRef 1))
              9 (.heapRef 0)) 4 (.i32 0),
          { objects := #[.longArray zeroL, .longArray zeroL, .longArray zeroL, .longArray zeroL,
                         .longArray zeroL, .byteArray zeroB] }, {}⟩ := by
    rw [Jvm.runJvmResFast_stepBlockChunk fbHooks 9 (f + 11)]
    rfl
  refine h21_30.trans ?_
  conv => lhs; arg 5; whnf
  rw [fb_fast_step rfl (by simp) (hNewIntArr _ _ _ _)]
  rw [fb_fast_step rfl (by simp) rfl]
  rfl

private theorem fb_cfa_53_75 (capNat : Nat) (hcapLt31 : capNat < 2 ^ 31)
    (l0 l1 l2 l3 l4 : Array UInt64) (b5 : Array UInt8) (a6 : Array UInt32)
    (ls : Nat → FBVal) (f : Nat)
    (hl1 : ls 1 = .i32 (UInt32.ofNat capNat)) (hl5 : ls 5 = .heapRef 6)
    (hl9 : ls 9 = .heapRef 0) (hl10 : ls 10 = .heapRef 1) (hl11 : ls 11 = .heapRef 2)
    (hl12 : ls 12 = .heapRef 3) (hl13 : ls 13 = .heapRef 4) (hl14 : ls 14 = .heapRef 5) :
    let jh53 : Jvm.JvmHeap FlatBridgeExt :=
      { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                     .longArray l4, .byteArray b5, .intArray a6] }
    let jh75 : Jvm.JvmHeap FlatBridgeExt :=
      { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                     .longArray l4, .byteArray b5, .intArray a6, .intArray (Array.replicate capNat 0)] }
    let ls75 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal ls
        15 (.heapRef 6)) 15 (.heapRef 6)) 14 (.heapRef 5)) 13 (.heapRef 4)) 12 (.heapRef 3))
        11 (.heapRef 2)) 10 (.heapRef 1)) 9 (.heapRef 0)) 4 (.i32 0)) 5 (.heapRef 7)
    Jvm.runJvmResFast fbHooks (f + 22) FlatHashLifeCellStateKt_createFlatArena_prog
      53 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 53) ⟨53, [], ls, jh53, {}⟩ =
    Jvm.runJvmResFast fbHooks f FlatHashLifeCellStateKt_createFlatArena_prog
      75 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 75) ⟨75, [], ls75, jh75, {}⟩ := by
  dsimp only
  have hcapSlt0 : (UInt32.ofNat capNat).toBitVec.slt 0#32 = false := fb_u32_slt_zero_of_lt capNat hcapLt31
  have hcapToNat : (UInt32.ofNat capNat).toNat = capNat := Nat.mod_eq_of_lt (by omega : capNat < 4294967296)
  conv => lhs; arg 5; whnf
  rw [fb_fast_aload hl5]
  rw [fb_fast_step rfl (by simp) (fb_step_box_uintArray (arr := a6) rfl)]
  rw [fb_fast_step rfl (by simp) rfl]
  rw [fb_fast_aload (v := .heapRef 0) (by simp [Jvm.setLocal, hl9])]
  rw [fb_fast_aload (v := .heapRef 1) (by simp [Jvm.setLocal, hl10])]
  rw [fb_fast_aload (v := .heapRef 2) (by simp [Jvm.setLocal, hl11])]
  rw [fb_fast_aload (v := .heapRef 3) (by simp [Jvm.setLocal, hl12])]
  rw [fb_fast_aload (v := .heapRef 4) (by simp [Jvm.setLocal, hl13])]
  rw [fb_fast_aload (v := .heapRef 5) (by simp [Jvm.setLocal, hl14])]
  rw [fb_fast_aload (v := .heapRef 6) (by simp [Jvm.setLocal])]
  have h63_72 :
      Jvm.runJvmResFast fbHooks (f + 12) FlatHashLifeCellStateKt_createFlatArena_prog
        63 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 63)
        ⟨63, [.heapRef 6, .heapRef 5, .heapRef 4, .heapRef 3, .heapRef 2, .heapRef 1, .heapRef 0],
          Jvm.setLocal ls 15 (.heapRef 6),
          { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                         .longArray l4, .byteArray b5, .intArray a6] }, {}⟩ =
      Jvm.runJvmResFast fbHooks (f + 3) FlatHashLifeCellStateKt_createFlatArena_prog
        72 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 72)
        ⟨72, [],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal ls
              15 (.heapRef 6)) 15 (.heapRef 6)) 14 (.heapRef 5)) 13 (.heapRef 4)) 12 (.heapRef 3))
              11 (.heapRef 2)) 10 (.heapRef 1)) 9 (.heapRef 0)) 4 (.i32 0),
          { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                         .longArray l4, .byteArray b5, .intArray a6] }, {}⟩ := by
    rw [Jvm.runJvmResFast_stepBlockChunk fbHooks 9 (f + 12)]
    rfl
  refine h63_72.trans ?_
  conv => lhs; arg 5; whnf
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) (by simp [Jvm.setLocal, hl1])]
  have hnew73 : ∀ (ls' : Nat → FBVal),
      Jvm.stepInstr fbHooks (.newarray "int")
        ⟨73, [.i32 (UInt32.ofNat capNat)], ls',
          { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                         .longArray l4, .byteArray b5, .intArray a6] }, {}⟩ =
      Sum.inl (some ⟨74, [.heapRef 7], ls',
        { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                       .longArray l4, .byteArray b5, .intArray a6, .intArray (Array.replicate capNat 0)] }, {}⟩) := fun ls' => by
    simpa [hcapToNat, Jvm.JvmHeap.alloc] using
      fb_step_new_intArray (pc := 73) (stk := []) (ls := ls')
        (jh := { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                              .longArray l4, .byteArray b5, .intArray a6] }) (hp := {}) hcapSlt0
  rw [fb_fast_step rfl (by simp) (hnew73 _)]
  rw [fb_fast_step rfl (by simp) rfl]
  rfl

private theorem fb_cfa_96_142 (capNat : Nat) (hcapLt31 : capNat < 2 ^ 31)
    (l0 l1 l2 l3 l4 : Array UInt64) (b5 : Array UInt8) (a6 a7 : Array UInt32)
    (ls : Nat → FBVal) (f : Nat)
    (hl1 : ls 1 = .i32 (UInt32.ofNat capNat)) (hl2 : ls 2 = .i32 (UInt32.ofNat capNat - 1))
    (hl5 : ls 5 = .heapRef 7)
    (hl9 : ls 9 = .heapRef 0) (hl10 : ls 10 = .heapRef 1) (hl11 : ls 11 = .heapRef 2)
    (hl12 : ls 12 = .heapRef 3) (hl13 : ls 13 = .heapRef 4) (hl14 : ls 14 = .heapRef 5)
    (hl15 : ls 15 = .heapRef 6) :
    let zeroL := Array.replicate capNat (0 : UInt64)
    let zeroB := Array.replicate capNat (0 : UInt8)
    let zeroI := Array.replicate capNat (0 : UInt32)
    let jh96 : Jvm.JvmHeap FlatBridgeExt :=
      { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                     .longArray l4, .byteArray b5, .intArray a6, .intArray a7] }
    let jh142 : Jvm.JvmHeap FlatBridgeExt :=
      { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                     .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                     .intArray zeroI, .intArray zeroI, .intArray zeroI, .intArray zeroI,
                     .byteArray zeroB, .longArray zeroL, .intArray zeroI] }
    let ls142 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal ls
        16 (.heapRef 7)) 24 (.heapRef 13)) 23 (.heapRef 12)) 22 (.heapRef 11)) 21 (.heapRef 10))
        20 (.heapRef 9)) 19 (.heapRef 8)) 18 (.i32 (UInt32.ofNat capNat - 1))) 17 (.i32 0))
        16 (.heapRef 7)) 15 (.heapRef 6)) 14 (.heapRef 5)) 13 (.heapRef 4)) 12 (.heapRef 3))
        11 (.heapRef 2)) 10 (.heapRef 1)) 9 (.heapRef 0)) 4 (.i32 0)) 5 (.heapRef 14)
    Jvm.runJvmResFast fbHooks (f + 46) FlatHashLifeCellStateKt_createFlatArena_prog
      96 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 96) ⟨96, [], ls, jh96, {}⟩ =
    Jvm.runJvmResFast fbHooks f FlatHashLifeCellStateKt_createFlatArena_prog
      142 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 142) ⟨142, [], ls142, jh142, {}⟩ := by
  dsimp only
  have hcapSlt0 : (UInt32.ofNat capNat).toBitVec.slt 0#32 = false := fb_u32_slt_zero_of_lt capNat hcapLt31
  have hcapToNat : (UInt32.ofNat capNat).toNat = capNat := Nat.mod_eq_of_lt (by omega : capNat < 4294967296)
  let zeroL := Array.replicate capNat (0 : UInt64)
  let zeroB := Array.replicate capNat (0 : UInt8)
  let zeroI := Array.replicate capNat (0 : UInt32)
  have hUIntAlloc : ∀ (pc : Nat) (stk : List FBVal) (ls' : Nat → FBVal) (jh : Jvm.JvmHeap FlatBridgeExt),
      Jvm.stepInstr fbHooks (.invokestatic "kotlin/UIntArray" "constructor-impl" "(I)[I")
        ⟨pc, .i32 (UInt32.ofNat capNat) :: stk, ls', jh, {}⟩ =
      Sum.inl (some ⟨pc + 1, .heapRef (jh.alloc (.intArray zeroI)).1 :: stk, ls',
        (jh.alloc (.intArray zeroI)).2, {}⟩) := fun pc stk ls' jh => by
    simpa [hcapToNat, zeroI] using fb_step_new_uintArray (pc := pc) (stk := stk) (ls := ls') (jh := jh) (hp := {}) hcapSlt0
  have hUByteAlloc : ∀ (pc : Nat) (stk : List FBVal) (ls' : Nat → FBVal) (jh : Jvm.JvmHeap FlatBridgeExt),
      Jvm.stepInstr fbHooks (.invokestatic "kotlin/UByteArray" "constructor-impl" "(I)[B")
        ⟨pc, .i32 (UInt32.ofNat capNat) :: stk, ls', jh, {}⟩ =
      Sum.inl (some ⟨pc + 1, .heapRef (jh.alloc (.byteArray zeroB)).1 :: stk, ls',
        (jh.alloc (.byteArray zeroB)).2, {}⟩) := fun pc stk ls' jh => by
    simpa [hcapToNat, zeroB] using fb_step_new_ubyteArray (pc := pc) (stk := stk) (ls := ls') (jh := jh) (hp := {}) hcapSlt0
  have hULongAlloc : ∀ (pc : Nat) (stk : List FBVal) (ls' : Nat → FBVal) (jh : Jvm.JvmHeap FlatBridgeExt),
      Jvm.stepInstr fbHooks (.invokestatic "kotlin/ULongArray" "constructor-impl" "(I)[J")
        ⟨pc, .i32 (UInt32.ofNat capNat) :: stk, ls', jh, {}⟩ =
      Sum.inl (some ⟨pc + 1, .heapRef (jh.alloc (.longArray zeroL)).1 :: stk, ls',
        (jh.alloc (.longArray zeroL)).2, {}⟩) := fun pc stk ls' jh => by
    simpa [hcapToNat, zeroL] using fb_step_new_ulongArray (pc := pc) (stk := stk) (ls := ls') (jh := jh) (hp := {}) hcapSlt0
  have hNewIntArr : ∀ (pc : Nat) (stk : List FBVal) (ls' : Nat → FBVal) (jh : Jvm.JvmHeap FlatBridgeExt),
      Jvm.stepInstr fbHooks (.newarray "int")
        ⟨pc, .i32 (UInt32.ofNat capNat) :: stk, ls', jh, {}⟩ =
      Sum.inl (some ⟨pc + 1, .heapRef (jh.alloc (.intArray zeroI)).1 :: stk, ls',
        (jh.alloc (.intArray zeroI)).2, {}⟩) := fun pc stk ls' jh => by
    simpa [hcapToNat, zeroI] using fb_step_new_intArray (pc := pc) (stk := stk) (ls := ls') (jh := jh) (hp := {}) hcapSlt0
  conv => lhs; arg 5; whnf
  rw [fb_fast_aload hl5]
  rw [fb_fast_step rfl (by simp) (fb_step_box_uintArray (arr := a7) rfl)]
  rw [fb_fast_step rfl (by simp) rfl]
  rw [fb_fast_aload (v := .heapRef 0) (by simp [Jvm.setLocal, hl9])]
  rw [fb_fast_aload (v := .heapRef 1) (by simp [Jvm.setLocal, hl10])]
  rw [fb_fast_aload (v := .heapRef 2) (by simp [Jvm.setLocal, hl11])]
  rw [fb_fast_aload (v := .heapRef 3) (by simp [Jvm.setLocal, hl12])]
  rw [fb_fast_aload (v := .heapRef 4) (by simp [Jvm.setLocal, hl13])]
  rw [fb_fast_aload (v := .heapRef 5) (by simp [Jvm.setLocal, hl14])]
  rw [fb_fast_aload (v := .heapRef 6) (by simp [Jvm.setLocal, hl15])]
  rw [fb_fast_aload (v := .heapRef 7) (by simp [Jvm.setLocal])]
  rw [fb_fast_step rfl (by simp) rfl]
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat - 1)) (by simp [Jvm.setLocal, hl2])]
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) (by simp [Jvm.setLocal, hl1])]
  rw [fb_fast_step rfl (by simp) (hUIntAlloc _ _ _ _)]
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) (by simp [Jvm.setLocal, hl1])]
  rw [fb_fast_step rfl (by simp) (hUIntAlloc _ _ _ _)]
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) (by simp [Jvm.setLocal, hl1])]
  rw [fb_fast_step rfl (by simp) (hUIntAlloc _ _ _ _)]
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) (by simp [Jvm.setLocal, hl1])]
  rw [fb_fast_step rfl (by simp) (hUIntAlloc _ _ _ _)]
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) (by simp [Jvm.setLocal, hl1])]
  rw [fb_fast_step rfl (by simp) (hUByteAlloc _ _ _ _)]
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) (by simp [Jvm.setLocal, hl1])]
  rw [fb_fast_step rfl (by simp) (hULongAlloc _ _ _ _)]
  have h121_139 :
      Jvm.runJvmResFast fbHooks (f + 21) FlatHashLifeCellStateKt_createFlatArena_prog
        121 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 121)
        ⟨121,
          [.heapRef 13, .heapRef 12, .heapRef 11, .heapRef 10, .heapRef 9, .heapRef 8,
           .i32 (UInt32.ofNat capNat - 1), .i32 0, .heapRef 7, .heapRef 6, .heapRef 5,
           .heapRef 4, .heapRef 3, .heapRef 2, .heapRef 1, .heapRef 0],
          Jvm.setLocal ls 16 (.heapRef 7),
          { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                         .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                         .intArray zeroI, .intArray zeroI, .intArray zeroI, .intArray zeroI,
                         .byteArray zeroB, .longArray zeroL] }, {}⟩ =
      Jvm.runJvmResFast fbHooks (f + 3) FlatHashLifeCellStateKt_createFlatArena_prog
        139 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 139)
        ⟨139, [],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal ls
              16 (.heapRef 7)) 24 (.heapRef 13)) 23 (.heapRef 12)) 22 (.heapRef 11)) 21 (.heapRef 10))
              20 (.heapRef 9)) 19 (.heapRef 8)) 18 (.i32 (UInt32.ofNat capNat - 1))) 17 (.i32 0))
              16 (.heapRef 7)) 15 (.heapRef 6)) 14 (.heapRef 5)) 13 (.heapRef 4)) 12 (.heapRef 3))
              11 (.heapRef 2)) 10 (.heapRef 1)) 9 (.heapRef 0)) 4 (.i32 0),
          { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                         .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                         .intArray zeroI, .intArray zeroI, .intArray zeroI, .intArray zeroI,
                         .byteArray zeroB, .longArray zeroL] }, {}⟩ := by
    rw [Jvm.runJvmResFast_stepBlockChunk fbHooks 18 (f + 21)]
    rfl
  refine h121_139.trans ?_
  conv => lhs; arg 5; whnf
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) (by simp [Jvm.setLocal, hl1])]
  rw [fb_fast_step rfl (by simp) (hNewIntArr _ _ _ _)]
  rw [fb_fast_step rfl (by simp) rfl]
  rfl

private theorem fb_cfa_163_205 (capNat : Nat) (hcapLt31 : capNat < 2 ^ 31)
    (l0 l1 l2 l3 l4 l13 : Array UInt64) (b5 b12 : Array UInt8)
    (a6 a7 a8 a9 a10 a11 a14 : Array UInt32) (ls : Nat → FBVal) (f : Nat)
    (hl1 : ls 1 = .i32 (UInt32.ofNat capNat)) (hl5 : ls 5 = .heapRef 14)
    (hl9 : ls 9 = .heapRef 0) (hl10 : ls 10 = .heapRef 1) (hl11 : ls 11 = .heapRef 2)
    (hl12 : ls 12 = .heapRef 3) (hl13 : ls 13 = .heapRef 4) (hl14 : ls 14 = .heapRef 5)
    (hl15 : ls 15 = .heapRef 6) (hl16 : ls 16 = .heapRef 7) (hl17 : ls 17 = .i32 0)
    (hl18 : ls 18 = .i32 (UInt32.ofNat capNat - 1)) (hl19 : ls 19 = .heapRef 8)
    (hl20 : ls 20 = .heapRef 9) (hl21 : ls 21 = .heapRef 10) (hl22 : ls 22 = .heapRef 11)
    (hl23 : ls 23 = .heapRef 12) (hl24 : ls 24 = .heapRef 13) :
    let jh163 : Jvm.JvmHeap FlatBridgeExt :=
      { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                     .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                     .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                     .byteArray b12, .longArray l13, .intArray a14] }
    let jh205 : Jvm.JvmHeap FlatBridgeExt :=
      { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                     .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                     .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                     .byteArray b12, .longArray l13, .intArray a14, .intArray (Array.replicate capNat 0)] }
    let ls205 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal ls
        25 (.heapRef 14)) 25 (.heapRef 14)) 24 (.heapRef 13)) 23 (.heapRef 12)) 22 (.heapRef 11))
        21 (.heapRef 10)) 20 (.heapRef 9)) 19 (.heapRef 8)) 18 (.i32 (UInt32.ofNat capNat - 1)))
        17 (.i32 0)) 16 (.heapRef 7)) 15 (.heapRef 6)) 14 (.heapRef 5)) 13 (.heapRef 4))
        12 (.heapRef 3)) 11 (.heapRef 2)) 10 (.heapRef 1)) 9 (.heapRef 0)) 4 (.i32 0)) 5 (.heapRef 15)
    Jvm.runJvmResFast fbHooks (f + 42) FlatHashLifeCellStateKt_createFlatArena_prog
      163 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 163) ⟨163, [], ls, jh163, {}⟩ =
    Jvm.runJvmResFast fbHooks f FlatHashLifeCellStateKt_createFlatArena_prog
      205 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 205) ⟨205, [], ls205, jh205, {}⟩ := by
  dsimp only
  have hcapSlt0 : (UInt32.ofNat capNat).toBitVec.slt 0#32 = false := fb_u32_slt_zero_of_lt capNat hcapLt31
  have hcapToNat : (UInt32.ofNat capNat).toNat = capNat := Nat.mod_eq_of_lt (by omega : capNat < 4294967296)
  conv => lhs; arg 5; whnf
  rw [fb_fast_aload hl5]
  rw [fb_fast_step rfl (by simp) (fb_step_box_uintArray (arr := a14) rfl)]
  rw [fb_fast_step rfl (by simp) rfl]
  rw [fb_fast_aload (v := .heapRef 0) (by simp [Jvm.setLocal, hl9])]
  rw [fb_fast_aload (v := .heapRef 1) (by simp [Jvm.setLocal, hl10])]
  rw [fb_fast_aload (v := .heapRef 2) (by simp [Jvm.setLocal, hl11])]
  rw [fb_fast_aload (v := .heapRef 3) (by simp [Jvm.setLocal, hl12])]
  rw [fb_fast_aload (v := .heapRef 4) (by simp [Jvm.setLocal, hl13])]
  rw [fb_fast_aload (v := .heapRef 5) (by simp [Jvm.setLocal, hl14])]
  rw [fb_fast_aload (v := .heapRef 6) (by simp [Jvm.setLocal, hl15])]
  rw [fb_fast_aload (v := .heapRef 7) (by simp [Jvm.setLocal, hl16])]
  rw [fb_fast_iload (v := .i32 0) (by simp [Jvm.setLocal, hl17])]
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat - 1)) (by simp [Jvm.setLocal, hl18])]
  rw [fb_fast_aload (v := .heapRef 8) (by simp [Jvm.setLocal, hl19])]
  rw [fb_fast_aload (v := .heapRef 9) (by simp [Jvm.setLocal, hl20])]
  rw [fb_fast_aload (v := .heapRef 10) (by simp [Jvm.setLocal, hl21])]
  rw [fb_fast_aload (v := .heapRef 11) (by simp [Jvm.setLocal, hl22])]
  rw [fb_fast_aload (v := .heapRef 12) (by simp [Jvm.setLocal, hl23])]
  rw [fb_fast_aload (v := .heapRef 13) (by simp [Jvm.setLocal, hl24])]
  rw [fb_fast_aload (v := .heapRef 14) (by simp [Jvm.setLocal])]
  have h183_202 :
      Jvm.runJvmResFast fbHooks (f + 22) FlatHashLifeCellStateKt_createFlatArena_prog
        183 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 183)
        ⟨183,
          [.heapRef 14, .heapRef 13, .heapRef 12, .heapRef 11, .heapRef 10, .heapRef 9, .heapRef 8,
           .i32 (UInt32.ofNat capNat - 1), .i32 0, .heapRef 7, .heapRef 6, .heapRef 5,
           .heapRef 4, .heapRef 3, .heapRef 2, .heapRef 1, .heapRef 0],
          Jvm.setLocal ls 25 (.heapRef 14),
          { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                         .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                         .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                         .byteArray b12, .longArray l13, .intArray a14] }, {}⟩ =
      Jvm.runJvmResFast fbHooks (f + 3) FlatHashLifeCellStateKt_createFlatArena_prog
        202 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 202)
        ⟨202, [],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal ls
              25 (.heapRef 14)) 25 (.heapRef 14)) 24 (.heapRef 13)) 23 (.heapRef 12)) 22 (.heapRef 11))
              21 (.heapRef 10)) 20 (.heapRef 9)) 19 (.heapRef 8)) 18 (.i32 (UInt32.ofNat capNat - 1)))
              17 (.i32 0)) 16 (.heapRef 7)) 15 (.heapRef 6)) 14 (.heapRef 5)) 13 (.heapRef 4))
              12 (.heapRef 3)) 11 (.heapRef 2)) 10 (.heapRef 1)) 9 (.heapRef 0)) 4 (.i32 0),
          { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                         .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                         .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                         .byteArray b12, .longArray l13, .intArray a14] }, {}⟩ := by
    rw [Jvm.runJvmResFast_stepBlockChunk fbHooks 19 (f + 22)]
    rfl
  refine h183_202.trans ?_
  conv => lhs; arg 5; whnf
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) (by simp [Jvm.setLocal, hl1])]
  have hnew : ∀ (ls' : Nat → FBVal),
      Jvm.stepInstr fbHooks (.newarray "int")
        ⟨203, [.i32 (UInt32.ofNat capNat)], ls',
          { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                         .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                         .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                         .byteArray b12, .longArray l13, .intArray a14] }, {}⟩ =
      Sum.inl (some ⟨204, [.heapRef 15], ls',
        { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                       .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                       .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                       .byteArray b12, .longArray l13, .intArray a14, .intArray (Array.replicate capNat 0)] }, {}⟩) := fun ls' => by
    simpa [hcapToNat, Jvm.JvmHeap.alloc] using
      fb_step_new_intArray (pc := 203) (stk := []) (ls := ls')
        (jh := { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                              .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                              .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                              .byteArray b12, .longArray l13, .intArray a14] }) (hp := {}) hcapSlt0
  rw [fb_fast_step rfl (by simp) (hnew _)]
  rw [fb_fast_step rfl (by simp) rfl]
  rfl

private theorem fb_cfa_226_270 (capNat : Nat) (hcapLt31 : capNat < 2 ^ 31)
    (l0 l1 l2 l3 l4 l13 : Array UInt64) (b5 b12 : Array UInt8)
    (a6 a7 a8 a9 a10 a11 a14 a15 : Array UInt32) (ls : Nat → FBVal) (f : Nat)
    (hl1 : ls 1 = .i32 (UInt32.ofNat capNat)) (hl5 : ls 5 = .heapRef 15)
    (hl9 : ls 9 = .heapRef 0) (hl10 : ls 10 = .heapRef 1) (hl11 : ls 11 = .heapRef 2)
    (hl12 : ls 12 = .heapRef 3) (hl13 : ls 13 = .heapRef 4) (hl14 : ls 14 = .heapRef 5)
    (hl15 : ls 15 = .heapRef 6) (hl16 : ls 16 = .heapRef 7) (hl17 : ls 17 = .i32 0)
    (hl18 : ls 18 = .i32 (UInt32.ofNat capNat - 1)) (hl19 : ls 19 = .heapRef 8)
    (hl20 : ls 20 = .heapRef 9) (hl21 : ls 21 = .heapRef 10) (hl22 : ls 22 = .heapRef 11)
    (hl23 : ls 23 = .heapRef 12) (hl24 : ls 24 = .heapRef 13) (hl25 : ls 25 = .heapRef 14) :
    let jh226 : Jvm.JvmHeap FlatBridgeExt :=
      { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                     .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                     .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                     .byteArray b12, .longArray l13, .intArray a14, .intArray a15] }
    let jh270 : Jvm.JvmHeap FlatBridgeExt :=
      { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                     .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                     .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                     .byteArray b12, .longArray l13, .intArray a14, .intArray a15,
                     .intArray (Array.replicate capNat 0)] }
    let ls270 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal ls
        26 (.heapRef 15)) 26 (.heapRef 15)) 25 (.heapRef 14)) 24 (.heapRef 13)) 23 (.heapRef 12))
        22 (.heapRef 11)) 21 (.heapRef 10)) 20 (.heapRef 9)) 19 (.heapRef 8))
        18 (.i32 (UInt32.ofNat capNat - 1))) 17 (.i32 0)) 16 (.heapRef 7)) 15 (.heapRef 6))
        14 (.heapRef 5)) 13 (.heapRef 4)) 12 (.heapRef 3)) 11 (.heapRef 2)) 10 (.heapRef 1))
        9 (.heapRef 0)) 4 (.i32 0)) 5 (.heapRef 16)
    Jvm.runJvmResFast fbHooks (f + 44) FlatHashLifeCellStateKt_createFlatArena_prog
      226 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 226) ⟨226, [], ls, jh226, {}⟩ =
    Jvm.runJvmResFast fbHooks f FlatHashLifeCellStateKt_createFlatArena_prog
      270 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 270) ⟨270, [], ls270, jh270, {}⟩ := by
  dsimp only
  have hcapSlt0 : (UInt32.ofNat capNat).toBitVec.slt 0#32 = false := fb_u32_slt_zero_of_lt capNat hcapLt31
  have hcapToNat : (UInt32.ofNat capNat).toNat = capNat := Nat.mod_eq_of_lt (by omega : capNat < 4294967296)
  conv => lhs; arg 5; whnf
  rw [fb_fast_aload hl5]
  rw [fb_fast_step rfl (by simp) (fb_step_box_uintArray (arr := a15) rfl)]
  rw [fb_fast_step rfl (by simp) rfl]
  rw [fb_fast_aload (v := .heapRef 0) (by simp [Jvm.setLocal, hl9])]
  rw [fb_fast_aload (v := .heapRef 1) (by simp [Jvm.setLocal, hl10])]
  rw [fb_fast_aload (v := .heapRef 2) (by simp [Jvm.setLocal, hl11])]
  rw [fb_fast_aload (v := .heapRef 3) (by simp [Jvm.setLocal, hl12])]
  rw [fb_fast_aload (v := .heapRef 4) (by simp [Jvm.setLocal, hl13])]
  rw [fb_fast_aload (v := .heapRef 5) (by simp [Jvm.setLocal, hl14])]
  rw [fb_fast_aload (v := .heapRef 6) (by simp [Jvm.setLocal, hl15])]
  rw [fb_fast_aload (v := .heapRef 7) (by simp [Jvm.setLocal, hl16])]
  rw [fb_fast_iload (v := .i32 0) (by simp [Jvm.setLocal, hl17])]
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat - 1)) (by simp [Jvm.setLocal, hl18])]
  rw [fb_fast_aload (v := .heapRef 8) (by simp [Jvm.setLocal, hl19])]
  rw [fb_fast_aload (v := .heapRef 9) (by simp [Jvm.setLocal, hl20])]
  rw [fb_fast_aload (v := .heapRef 10) (by simp [Jvm.setLocal, hl21])]
  rw [fb_fast_aload (v := .heapRef 11) (by simp [Jvm.setLocal, hl22])]
  rw [fb_fast_aload (v := .heapRef 12) (by simp [Jvm.setLocal, hl23])]
  rw [fb_fast_aload (v := .heapRef 13) (by simp [Jvm.setLocal, hl24])]
  rw [fb_fast_aload (v := .heapRef 14) (by simp [Jvm.setLocal, hl25])]
  rw [fb_fast_aload (v := .heapRef 15) (by simp [Jvm.setLocal])]
  have h247_267 :
      Jvm.runJvmResFast fbHooks (f + 23) FlatHashLifeCellStateKt_createFlatArena_prog
        247 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 247)
        ⟨247,
          [.heapRef 15, .heapRef 14, .heapRef 13, .heapRef 12, .heapRef 11, .heapRef 10, .heapRef 9, .heapRef 8,
           .i32 (UInt32.ofNat capNat - 1), .i32 0, .heapRef 7, .heapRef 6, .heapRef 5,
           .heapRef 4, .heapRef 3, .heapRef 2, .heapRef 1, .heapRef 0],
          Jvm.setLocal ls 26 (.heapRef 15),
          { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                         .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                         .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                         .byteArray b12, .longArray l13, .intArray a14, .intArray a15] }, {}⟩ =
      Jvm.runJvmResFast fbHooks (f + 3) FlatHashLifeCellStateKt_createFlatArena_prog
        267 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 267)
        ⟨267, [],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal ls
              26 (.heapRef 15)) 26 (.heapRef 15)) 25 (.heapRef 14)) 24 (.heapRef 13)) 23 (.heapRef 12))
              22 (.heapRef 11)) 21 (.heapRef 10)) 20 (.heapRef 9)) 19 (.heapRef 8))
              18 (.i32 (UInt32.ofNat capNat - 1))) 17 (.i32 0)) 16 (.heapRef 7)) 15 (.heapRef 6))
              14 (.heapRef 5)) 13 (.heapRef 4)) 12 (.heapRef 3)) 11 (.heapRef 2)) 10 (.heapRef 1))
              9 (.heapRef 0)) 4 (.i32 0),
          { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                         .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                         .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                         .byteArray b12, .longArray l13, .intArray a14, .intArray a15] }, {}⟩ := by
    rw [Jvm.runJvmResFast_stepBlockChunk fbHooks 20 (f + 23)]
    rfl
  refine h247_267.trans ?_
  conv => lhs; arg 5; whnf
  rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) (by simp [Jvm.setLocal, hl1])]
  have hnew : ∀ (ls' : Nat → FBVal),
      Jvm.stepInstr fbHooks (.newarray "int")
        ⟨268, [.i32 (UInt32.ofNat capNat)], ls',
          { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                         .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                         .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                         .byteArray b12, .longArray l13, .intArray a14, .intArray a15] }, {}⟩ =
      Sum.inl (some ⟨269, [.heapRef 16], ls',
        { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                       .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                       .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                       .byteArray b12, .longArray l13, .intArray a14, .intArray a15,
                       .intArray (Array.replicate capNat 0)] }, {}⟩) := fun ls' => by
    simpa [hcapToNat, Jvm.JvmHeap.alloc] using
      fb_step_new_intArray (pc := 268) (stk := []) (ls := ls')
        (jh := { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                              .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                              .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                              .byteArray b12, .longArray l13, .intArray a14, .intArray a15] }) (hp := {}) hcapSlt0
  rw [fb_fast_step rfl (by simp) (hnew _)]
  rw [fb_fast_step rfl (by simp) rfl]
  rfl

private theorem fb_cfa_291_fin (capNat : Nat) (hcapLt : capNat < 2 ^ 30)
    (l0 l1 l2 l3 l4 l13 : Array UInt64) (b5 b12 : Array UInt8)
    (a6 a7 a8 a9 a10 a11 a14 a15 a16 : Array UInt32) (ls : Nat → FBVal) (extra : Nat)
    (hl1 : ls 1 = .i32 (UInt32.ofNat capNat)) (hl2 : ls 2 = .i32 (UInt32.ofNat capNat - 1))
    (hl5 : ls 5 = .heapRef 16)
    (hl9 : ls 9 = .heapRef 0) (hl10 : ls 10 = .heapRef 1) (hl11 : ls 11 = .heapRef 2)
    (hl12 : ls 12 = .heapRef 3) (hl13 : ls 13 = .heapRef 4) (hl14 : ls 14 = .heapRef 5)
    (hl15 : ls 15 = .heapRef 6) (hl16 : ls 16 = .heapRef 7) (hl17 : ls 17 = .i32 0)
    (hl18 : ls 18 = .i32 (UInt32.ofNat capNat - 1)) (hl19 : ls 19 = .heapRef 8)
    (hl20 : ls 20 = .heapRef 9) (hl21 : ls 21 = .heapRef 10) (hl22 : ls 22 = .heapRef 11)
    (hl23 : ls 23 = .heapRef 12) (hl24 : ls 24 = .heapRef 13) (hl25 : ls 25 = .heapRef 14)
    (hl26 : ls 26 = .heapRef 15) :
    let jh291 : Jvm.JvmHeap FlatBridgeExt :=
      { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                     .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                     .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                     .byteArray b12, .longArray l13, .intArray a14, .intArray a15,
                     .intArray a16] }
    let remapL4Nat := if (256 : UInt32).toBitVec.slt (UInt32.ofNat capNat).toBitVec then capNat else 256
    ∃ endSt,
      Jvm.runJvmResFast fbHooks (156 + extra) FlatHashLifeCellStateKt_createFlatArena_prog
        291 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 291)
        ⟨291, [], ls, jh291, {}⟩ = some (.heapRef 19, endSt) ∧
      endSt.heap.initEmptyCalledFor = [19] ∧
      fbGetField? endSt.jvmHeap 19 "l4Count" = some (.i32 0) ∧
      fbGetField? endSt.jvmHeap 19 "l4Mask" = some (.i32 (UInt32.ofNat capNat - 1)) ∧
      fbGetField? endSt.jvmHeap 19 "cellCount" = some (.i32 0) ∧
      fbGetField? endSt.jvmHeap 19 "cellMask" = some (.i32 (UInt32.ofNat capNat - 1)) ∧
      fbGetField? endSt.jvmHeap 19 "overflow" = some (.i32 0) ∧
      endSt.jvmHeap.get? 17 = some (.intArray (Array.replicate remapL4Nat 0)) ∧
      endSt.jvmHeap.get? 18 = some (.intArray (Array.replicate (capNat + 256) 0)) := by
  dsimp only
  let remapL4Nat := if (256 : UInt32).toBitVec.slt (UInt32.ofNat capNat).toBitVec then capNat else 256
  have hremapL4Lt : remapL4Nat < 2 ^ 31 := by dsimp only [remapL4Nat]; split <;> omega
  have hremapCellLt : capNat + 256 < 2 ^ 31 := by omega
  have hadd256 : UInt32.ofNat capNat + 256 = UInt32.ofNat (capNat + 256) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (capNat % 4294967296 + 256) % 4294967296 = (capNat + 256) % 4294967296; omega
  have hmaxEq : (if (256 : UInt32).toBitVec.slt (UInt32.ofNat capNat).toBitVec then UInt32.ofNat capNat else 256) =
      UInt32.ofNat remapL4Nat := by dsimp only [remapL4Nat]; split <;> rfl
  have hUIntAlloc : ∀ (pc : Nat) (n : Nat) (hn : n < 2 ^ 31) (stk : List FBVal) (ls' : Nat → FBVal)
      (jh : Jvm.JvmHeap FlatBridgeExt),
      Jvm.stepInstr fbHooks (.invokestatic "kotlin/UIntArray" "constructor-impl" "(I)[I")
        ⟨pc, .i32 (UInt32.ofNat n) :: stk, ls', jh, {}⟩ =
      Sum.inl (some ⟨pc + 1, .heapRef (jh.alloc (.intArray (Array.replicate n 0))).1 :: stk, ls',
        (jh.alloc (.intArray (Array.replicate n 0))).2, {}⟩) := fun pc n hn stk ls' jh => by
    have hslt : (UInt32.ofNat n).toBitVec.slt 0#32 = false := fb_u32_slt_zero_of_lt n hn
    have htn : (UInt32.ofNat n).toNat = n := Nat.mod_eq_of_lt (by omega : n < 4294967296)
    simpa [htn] using fb_step_new_uintArray (pc := pc) (stk := stk) (ls := ls') (jh := jh) (hp := {}) hslt
  let ls313 := Jvm.setLocal ls 27 (.heapRef 16)
  let stk313 : List FBVal :=
    [.heapRef 16, .heapRef 15, .heapRef 14, .heapRef 13, .heapRef 12, .heapRef 11, .heapRef 10, .heapRef 9,
     .heapRef 8, .i32 (UInt32.ofNat capNat - 1), .i32 0, .heapRef 7, .heapRef 6, .heapRef 5,
     .heapRef 4, .heapRef 3, .heapRef 2, .heapRef 1, .heapRef 0]
  let jh313 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                   .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                   .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                   .byteArray b12, .longArray l13, .intArray a14, .intArray a15,
                   .intArray a16] }
  let jh319 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[.longArray l0, .longArray l1, .longArray l2, .longArray l3,
                   .longArray l4, .byteArray b5, .intArray a6, .intArray a7,
                   .intArray a8, .intArray a9, .intArray a10, .intArray a11,
                   .byteArray b12, .longArray l13, .intArray a14, .intArray a15,
                   .intArray a16, .intArray (Array.replicate remapL4Nat 0)] }
  have h291_313 :
      Jvm.runJvmResFast fbHooks (extra + 156) FlatHashLifeCellStateKt_createFlatArena_prog
        291 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 291) ⟨291, [], ls, jh313, {}⟩ =
      Jvm.runJvmResFast fbHooks (extra + 134) FlatHashLifeCellStateKt_createFlatArena_prog
        313 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 313) ⟨313, stk313, ls313, jh313, {}⟩ := by
    conv => lhs; arg 5; whnf
    rw [fb_fast_aload hl5]
    rw [fb_fast_step rfl (by simp) (fb_step_box_uintArray (arr := a16) rfl)]
    rw [fb_fast_step rfl (by simp) rfl]
    rw [fb_fast_aload (v := .heapRef 0) (by simp [Jvm.setLocal, hl9])]
    rw [fb_fast_aload (v := .heapRef 1) (by simp [Jvm.setLocal, hl10])]
    rw [fb_fast_aload (v := .heapRef 2) (by simp [Jvm.setLocal, hl11])]
    rw [fb_fast_aload (v := .heapRef 3) (by simp [Jvm.setLocal, hl12])]
    rw [fb_fast_aload (v := .heapRef 4) (by simp [Jvm.setLocal, hl13])]
    rw [fb_fast_aload (v := .heapRef 5) (by simp [Jvm.setLocal, hl14])]
    rw [fb_fast_aload (v := .heapRef 6) (by simp [Jvm.setLocal, hl15])]
    rw [fb_fast_aload (v := .heapRef 7) (by simp [Jvm.setLocal, hl16])]
    rw [fb_fast_iload (v := .i32 0) (by simp [Jvm.setLocal, hl17])]
    rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat - 1)) (by simp [Jvm.setLocal, hl18])]
    rw [fb_fast_aload (v := .heapRef 8) (by simp [Jvm.setLocal, hl19])]
    rw [fb_fast_aload (v := .heapRef 9) (by simp [Jvm.setLocal, hl20])]
    rw [fb_fast_aload (v := .heapRef 10) (by simp [Jvm.setLocal, hl21])]
    rw [fb_fast_aload (v := .heapRef 11) (by simp [Jvm.setLocal, hl22])]
    rw [fb_fast_aload (v := .heapRef 12) (by simp [Jvm.setLocal, hl23])]
    rw [fb_fast_aload (v := .heapRef 13) (by simp [Jvm.setLocal, hl24])]
    rw [fb_fast_aload (v := .heapRef 14) (by simp [Jvm.setLocal, hl25])]
    rw [fb_fast_aload (v := .heapRef 15) (by simp [Jvm.setLocal, hl26])]
    rw [fb_fast_aload (v := .heapRef 16) (by simp [Jvm.setLocal])]
    rfl
  have h313_318 :
      Jvm.runJvmResFast fbHooks (extra + 134) FlatHashLifeCellStateKt_createFlatArena_prog
        313 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 313)
        ⟨313, stk313, ls313, jh313, {}⟩ =
      Jvm.runJvmResFast fbHooks (extra + 129) FlatHashLifeCellStateKt_createFlatArena_prog
        318 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 318)
        ⟨318, .i32 (UInt32.ofNat remapL4Nat) :: .i32 (UInt32.ofNat capNat - 1) :: .i32 0 :: stk313,
          ls313, jh313, {}⟩ := by
    conv => lhs; arg 5; whnf
    rw [fb_fast_step rfl (by simp) rfl]
    rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat - 1)) (by simp [ls313, Jvm.setLocal, hl2])]
    rw [fb_fast_step rfl (by simp) rfl]
    rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) (by simp [ls313, Jvm.setLocal, hl1])]
    rw [fb_fast_step rfl (by simp) fb_step_math_max]
    rw [hmaxEq]
    rfl
  have h319_322 :
      Jvm.runJvmResFast fbHooks (extra + 128) FlatHashLifeCellStateKt_createFlatArena_prog
        319 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 319)
        ⟨319, .heapRef 17 :: .i32 (UInt32.ofNat capNat - 1) :: .i32 0 :: stk313, ls313, jh319, {}⟩ =
      Jvm.runJvmResFast fbHooks (extra + 125) FlatHashLifeCellStateKt_createFlatArena_prog
        322 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 322)
        ⟨322, .i32 (UInt32.ofNat (capNat + 256)) :: .heapRef 17 :: .i32 (UInt32.ofNat capNat - 1) :: .i32 0 :: stk313,
          ls313, jh319, {}⟩ := by
    conv => lhs; arg 5; whnf
    rw [fb_fast_iload (v := .i32 (UInt32.ofNat capNat)) (by simp [ls313, Jvm.setLocal, hl1])]
    rw [fb_fast_step rfl (by simp) rfl]
    rw [fb_fast_step rfl (by simp) rfl]
    rw [hadd256]
    rfl
  obtain ⟨endSt, hfin323, hinit323, hjh323⟩ :=
    fb_createFlatArena_tail (UInt32.ofNat capNat - 1) l0 l1 l2 l3 l4 l13
      b5 b12 a6 a7 a8 a9 a10 a11 a14 a15 a16
      (Array.replicate remapL4Nat 0) (Array.replicate (capNat + 256) 0) ls313 extra
  refine ⟨endSt, ?_, hinit323, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_comm 156 extra]
    refine h291_313.trans (h313_318.trans ?_)
    conv => lhs; arg 5; whnf
    rw [fb_fast_step rfl (by simp) (hUIntAlloc _ remapL4Nat hremapL4Lt _ _ _)]
    refine h319_322.trans ?_
    conv => lhs; arg 5; whnf
    rw [fb_fast_step rfl (by simp) (hUIntAlloc _ (capNat + 256) hremapCellLt _ _ _)]
    exact hfin323
  · rw [hjh323]; rfl
  · rw [hjh323]; rfl
  · rw [hjh323]; rfl
  · rw [hjh323]; rfl
  · rw [hjh323]; rfl
  · rw [hjh323]; rfl
  · rw [hjh323]; rfl

theorem flat_createFlatArena_equiv_extra (pow : UInt32) (hpow : pow.toNat < 30) (extra : Nat) :
    let cap : Nat := 2 ^ pow.toNat
    let remapL4Nat := if (256 : UInt32).toBitVec.slt (UInt32.ofNat cap).toBitVec then cap else 256
    ∃ addr endSt,
      Jvm.runJvmRes fbHooks (5 * (21 * cap + 3) + 342 + extra) FlatHashLifeCellStateKt_createFlatArena_prog
        (initFBState [(0, .i32 pow)]) = some (.heapRef addr, endSt) ∧
      endSt.heap.initEmptyCalledFor = [addr] ∧
      fbGetField? endSt.jvmHeap addr "l4Count" = some (.i32 0) ∧
      fbGetField? endSt.jvmHeap addr "l4Mask" = some (.i32 (UInt32.ofNat cap - 1)) ∧
      fbGetField? endSt.jvmHeap addr "cellCount" = some (.i32 0) ∧
      fbGetField? endSt.jvmHeap addr "cellMask" = some (.i32 (UInt32.ofNat cap - 1)) ∧
      fbGetField? endSt.jvmHeap addr "overflow" = some (.i32 0) ∧
      endSt.jvmHeap.get? 17 = some (.intArray (Array.replicate remapL4Nat 0)) ∧
      endSt.jvmHeap.get? 18 = some (.intArray (Array.replicate (cap + 256) 0)) := by
  dsimp only
  let capNat : Nat := 2 ^ pow.toNat
  have hcapLt : capNat < 2 ^ 30 := Nat.pow_lt_pow_right (by omega) hpow
  have hcapLt31 : capNat < 2 ^ 31 := by omega
  let st0 := initFBState [(0, .i32 pow)]
  let zeroL := Array.replicate capNat (0 : UInt64)
  let zeroB := Array.replicate capNat (0 : UInt8)
  let zeroI := Array.replicate capNat (0 : UInt32)
  let jh32 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[.longArray zeroL, .longArray zeroL, .longArray zeroL, .longArray zeroL,
                   .longArray zeroL, .byteArray zeroB, .intArray zeroI] }
  let locs32 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
      1 (.i32 (UInt32.ofNat capNat))) 2 (.i32 (UInt32.ofNat capNat - 1)))
      14 (.heapRef 5)) 13 (.heapRef 4)) 12 (.heapRef 3)) 11 (.heapRef 2)) 10 (.heapRef 1))
      9 (.heapRef 0)) 4 (.i32 0)) 5 (.heapRef 6)
  obtain ⟨locs53, arr6, _, hp53, hloop1⟩ :=
    fb_fill_loop_fast FlatHashLifeCellStateKt_createFlatArena_prog 32 15 16 17
      (FlatHashLifeCellStateKt_createFlatArena_prog.drop 53) rfl
      (by omega) (by omega) (by omega) capNat capNat (by omega) hcapLt31 6 zeroI locs32 jh32 {}
      (by simp [zeroI]) rfl rfl (by simp [locs32, Jvm.setLocal]) rfl
  let jh75 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[.longArray zeroL, .longArray zeroL, .longArray zeroL, .longArray zeroL,
                   .longArray zeroL, .byteArray zeroB, .intArray arr6, .intArray zeroI] }
  let locs75 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs53
      15 (.heapRef 6)) 15 (.heapRef 6)) 14 (.heapRef 5)) 13 (.heapRef 4)) 12 (.heapRef 3))
      11 (.heapRef 2)) 10 (.heapRef 1)) 9 (.heapRef 0)) 4 (.i32 0)) 5 (.heapRef 7)
  have hl53_1 : locs53 1 = .i32 (UInt32.ofNat capNat) := by rw [hp53 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl
  have hl53_2 : locs53 2 = .i32 (UInt32.ofNat capNat - 1) := by rw [hp53 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl
  obtain ⟨locs96, arr7, _, hp96, hloop2⟩ :=
    fb_fill_loop_fast FlatHashLifeCellStateKt_createFlatArena_prog 75 16 17 18
      (FlatHashLifeCellStateKt_createFlatArena_prog.drop 96) rfl
      (by omega) (by omega) (by omega) capNat capNat (by omega) hcapLt31 7 zeroI locs75 jh75 {}
      (by simp [zeroI]) rfl (by simp [locs75, Jvm.setLocal, hl53_1]) (by simp [locs75, Jvm.setLocal]) (by simp [locs75, Jvm.setLocal])
  let jh142 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[.longArray zeroL, .longArray zeroL, .longArray zeroL, .longArray zeroL,
                   .longArray zeroL, .byteArray zeroB, .intArray arr6, .intArray arr7,
                   .intArray zeroI, .intArray zeroI, .intArray zeroI, .intArray zeroI,
                   .byteArray zeroB, .longArray zeroL, .intArray zeroI] }
  let locs142 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal locs96
      16 (.heapRef 7)) 24 (.heapRef 13)) 23 (.heapRef 12)) 22 (.heapRef 11)) 21 (.heapRef 10))
      20 (.heapRef 9)) 19 (.heapRef 8)) 18 (.i32 (UInt32.ofNat capNat - 1))) 17 (.i32 0))
      16 (.heapRef 7)) 15 (.heapRef 6)) 14 (.heapRef 5)) 13 (.heapRef 4)) 12 (.heapRef 3))
      11 (.heapRef 2)) 10 (.heapRef 1)) 9 (.heapRef 0)) 4 (.i32 0)) 5 (.heapRef 14)
  have hl96_1 : locs96 1 = .i32 (UInt32.ofNat capNat) := by rw [hp96 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs75, Jvm.setLocal, hl53_1]
  have hl96_2 : locs96 2 = .i32 (UInt32.ofNat capNat - 1) := by rw [hp96 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs75, Jvm.setLocal, hl53_2]
  obtain ⟨locs163, arr14, _, hp163, hloop3⟩ :=
    fb_fill_loop_fast FlatHashLifeCellStateKt_createFlatArena_prog 142 25 26 27
      (FlatHashLifeCellStateKt_createFlatArena_prog.drop 163) rfl
      (by omega) (by omega) (by omega) capNat capNat (by omega) hcapLt31 14 zeroI locs142 jh142 {}
      (by simp [zeroI]) rfl (by simp [locs142, Jvm.setLocal, hl96_1]) (by simp [locs142, Jvm.setLocal]) (by simp [locs142, Jvm.setLocal])
  let jh205 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[.longArray zeroL, .longArray zeroL, .longArray zeroL, .longArray zeroL,
                   .longArray zeroL, .byteArray zeroB, .intArray arr6, .intArray arr7,
                   .intArray zeroI, .intArray zeroI, .intArray zeroI, .intArray zeroI,
                   .byteArray zeroB, .longArray zeroL, .intArray arr14, .intArray zeroI] }
  let locs205 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal locs163
      25 (.heapRef 14)) 25 (.heapRef 14)) 24 (.heapRef 13)) 23 (.heapRef 12)) 22 (.heapRef 11))
      21 (.heapRef 10)) 20 (.heapRef 9)) 19 (.heapRef 8)) 18 (.i32 (UInt32.ofNat capNat - 1)))
      17 (.i32 0)) 16 (.heapRef 7)) 15 (.heapRef 6)) 14 (.heapRef 5)) 13 (.heapRef 4))
      12 (.heapRef 3)) 11 (.heapRef 2)) 10 (.heapRef 1)) 9 (.heapRef 0)) 4 (.i32 0)) 5 (.heapRef 15)
  have hl163_1 : locs163 1 = .i32 (UInt32.ofNat capNat) := by rw [hp163 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal, hl96_1]
  have hl163_2 : locs163 2 = .i32 (UInt32.ofNat capNat - 1) := by rw [hp163 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal, hl96_2]
  obtain ⟨locs226, arr15, _, hp226, hloop4⟩ :=
    fb_fill_loop_fast FlatHashLifeCellStateKt_createFlatArena_prog 205 26 27 28
      (FlatHashLifeCellStateKt_createFlatArena_prog.drop 226) rfl
      (by omega) (by omega) (by omega) capNat capNat (by omega) hcapLt31 15 zeroI locs205 jh205 {}
      (by simp [zeroI]) rfl (by simp [locs205, Jvm.setLocal, hl163_1]) (by simp [locs205, Jvm.setLocal]) (by simp [locs205, Jvm.setLocal])
  let jh270 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[.longArray zeroL, .longArray zeroL, .longArray zeroL, .longArray zeroL,
                   .longArray zeroL, .byteArray zeroB, .intArray arr6, .intArray arr7,
                   .intArray zeroI, .intArray zeroI, .intArray zeroI, .intArray zeroI,
                   .byteArray zeroB, .longArray zeroL, .intArray arr14, .intArray arr15,
                   .intArray zeroI] }
  let locs270 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs226
      26 (.heapRef 15)) 26 (.heapRef 15)) 25 (.heapRef 14)) 24 (.heapRef 13)) 23 (.heapRef 12))
      22 (.heapRef 11)) 21 (.heapRef 10)) 20 (.heapRef 9)) 19 (.heapRef 8))
      18 (.i32 (UInt32.ofNat capNat - 1))) 17 (.i32 0)) 16 (.heapRef 7)) 15 (.heapRef 6))
      14 (.heapRef 5)) 13 (.heapRef 4)) 12 (.heapRef 3)) 11 (.heapRef 2)) 10 (.heapRef 1))
      9 (.heapRef 0)) 4 (.i32 0)) 5 (.heapRef 16)
  have hl226_1 : locs226 1 = .i32 (UInt32.ofNat capNat) := by rw [hp226 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal, hl163_1]
  have hl226_2 : locs226 2 = .i32 (UInt32.ofNat capNat - 1) := by rw [hp226 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal, hl163_2]
  obtain ⟨locs291, arr16, _, hp291, hloop5⟩ :=
    fb_fill_loop_fast FlatHashLifeCellStateKt_createFlatArena_prog 270 27 28 29
      (FlatHashLifeCellStateKt_createFlatArena_prog.drop 291) rfl
      (by omega) (by omega) (by omega) capNat capNat (by omega) hcapLt31 16 zeroI locs270 jh270 {}
      (by simp [zeroI]) rfl (by simp [locs270, Jvm.setLocal, hl226_1]) (by simp [locs270, Jvm.setLocal]) (by simp [locs270, Jvm.setLocal])
  have h53_75 := fun f => fb_cfa_53_75 capNat hcapLt31 zeroL zeroL zeroL zeroL zeroL zeroB arr6 locs53 f hl53_1
    (by rw [hp53 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl)
    (by rw [hp53 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl)
    (by rw [hp53 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl)
    (by rw [hp53 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl)
    (by rw [hp53 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl)
    (by rw [hp53 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl)
    (by rw [hp53 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl)
  have h96_142 := fun f => fb_cfa_96_142 capNat hcapLt31 zeroL zeroL zeroL zeroL zeroL zeroB arr6 arr7 locs96 f hl96_1 hl96_2
    (by rw [hp96 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs75, Jvm.setLocal])
    (by rw [hp96 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs75, Jvm.setLocal])
    (by rw [hp96 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs75, Jvm.setLocal])
    (by rw [hp96 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs75, Jvm.setLocal])
    (by rw [hp96 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs75, Jvm.setLocal])
    (by rw [hp96 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs75, Jvm.setLocal])
    (by rw [hp96 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs75, Jvm.setLocal])
    (by rw [hp96 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs75, Jvm.setLocal])
  have h163_205 := fun f => fb_cfa_163_205 capNat hcapLt31 zeroL zeroL zeroL zeroL zeroL zeroL zeroB zeroB arr6 arr7 zeroI zeroI zeroI zeroI arr14 locs163 f hl163_1
    (by rw [hp163 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 20 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 21 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
    (by rw [hp163 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs142, Jvm.setLocal])
  have h226_270 := fun f => fb_cfa_226_270 capNat hcapLt31 zeroL zeroL zeroL zeroL zeroL zeroL zeroB zeroB arr6 arr7 zeroI zeroI zeroI zeroI arr14 arr15 locs226 f hl226_1
    (by rw [hp226 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 20 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 21 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
    (by rw [hp226 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs205, Jvm.setLocal])
  obtain ⟨endSt, hfin, hinit, hl4c, hl4m, hcc, hcm, hovf, hr4, hrc⟩ := fb_cfa_291_fin capNat hcapLt zeroL zeroL zeroL zeroL zeroL zeroL zeroB zeroB arr6 arr7 zeroI zeroI zeroI zeroI arr14 arr15 arr16 locs291 extra
    (by rw [hp291 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal, hl226_1])
    (by rw [hp291 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal, hl226_2])
    (by rw [hp291 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 20 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 21 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
    (by rw [hp291 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs270, Jvm.setLocal])
  refine ⟨19, endSt, ?_, hinit, hl4c, hl4m, hcc, hcm, hovf, hr4, hrc⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 fbHooks _ _ _ _ rfl
  rw [show 5 * (21 * capNat + 3) + 342 + extra =
        (21 * capNat + 3 + ((21 * capNat + 3 + ((21 * capNat + 3 +
          ((21 * capNat + 3 + ((21 * capNat + 3 + (156 + extra)) + 44)) + 42)) + 46)) + 22)) + 32 by omega]
  exact (fb_cfa_0_32 pow hpow _).trans ((hloop1 _).trans ((h53_75 _).trans ((hloop2 _).trans
    ((h96_142 _).trans ((hloop3 _).trans ((h163_205 _).trans ((hloop4 _).trans
    ((h226_270 _).trans ((hloop5 _).trans hfin)))))))))

theorem flat_createFlatArena_equiv (pow : UInt32) (hpow : pow.toNat < 30) :
    let cap : Nat := 2 ^ pow.toNat
    let remapL4Nat := if (256 : UInt32).toBitVec.slt (UInt32.ofNat cap).toBitVec then cap else 256
    ∃ addr endSt,
      Jvm.runJvmRes fbHooks (5 * (21 * cap + 3) + 342) FlatHashLifeCellStateKt_createFlatArena_prog
        (initFBState [(0, .i32 pow)]) = some (.heapRef addr, endSt) ∧
      endSt.heap.initEmptyCalledFor = [addr] ∧
      fbGetField? endSt.jvmHeap addr "l4Count" = some (.i32 0) ∧
      fbGetField? endSt.jvmHeap addr "l4Mask" = some (.i32 (UInt32.ofNat cap - 1)) ∧
      fbGetField? endSt.jvmHeap addr "cellCount" = some (.i32 0) ∧
      fbGetField? endSt.jvmHeap addr "cellMask" = some (.i32 (UInt32.ofNat cap - 1)) ∧
      fbGetField? endSt.jvmHeap addr "overflow" = some (.i32 0) ∧
      endSt.jvmHeap.get? 17 = some (.intArray (Array.replicate remapL4Nat 0)) ∧
      endSt.jvmHeap.get? 18 = some (.intArray (Array.replicate (cap + 256) 0)) := by
  simpa using flat_createFlatArena_equiv_extra pow hpow 0

theorem flat_createFlatArena_pow0_equiv :
    ∃ addr endSt,
      Jvm.runJvmRes fbHooks 600 FlatHashLifeCellStateKt_createFlatArena_prog
        (initFBState [(0, .i32 0)]) = some (.heapRef addr, endSt) ∧
      endSt.heap.initEmptyCalledFor = [addr] ∧
      fbGetField? endSt.jvmHeap addr "l4Mask" = some (.i32 0) ∧
      fbGetField? endSt.jvmHeap addr "cellMask" = some (.i32 0) ∧
      fbGetField? endSt.jvmHeap addr "overflow" = some (.i32 0) := by
  obtain ⟨addr, endSt, hrun, hinit, -, hl4m, -, hcm, hovf, -, -⟩ :=
    flat_createFlatArena_equiv_extra 0 (by decide) 138
  exact ⟨addr, endSt, hrun, hinit, hl4m, hcm, hovf⟩

theorem flat_ensureScratchFor_equiv
    (srcL4Count thisL4Count srcCellCount thisCellCount
      thisRemapL4 srcRemapL4 thisRemapCell srcRemapCell : UInt32)
    (hl4 : !srcL4Count.toBitVec.slt 0#32)
    (hcell : !(srcCellCount + 256).toBitVec.slt 0#32) :
    let needL4 : UInt32 := if (256 : UInt32).toBitVec.slt srcL4Count.toBitVec then srcL4Count else 256
    let needCell : UInt32 := srcCellCount + 256
    ∃ endSt,
      Jvm.runJvmRes fbHooks 60 FlatHashLifeCellStateKt_ensureScratchFor_prog
        (initFBState [(0, .ext (.arena 0)), (1, .ext (.arena 1))]
          { l4CountOf := fun id => if id == 1 then srcL4Count else thisL4Count
            cellCountOf := fun id => if id == 1 then srcCellCount else thisCellCount
            remapL4SizeOf := fun id => if id == 0 then thisRemapL4 else srcRemapL4
            remapCellSizeOf := fun id => if id == 0 then thisRemapCell else srcRemapCell }) =
        some (.unit, endSt) ∧
      endSt.heap.remapL4SizeOf 0 = (if thisRemapL4.toBitVec.slt needL4.toBitVec then needL4 else thisRemapL4) ∧
      endSt.heap.remapCellSizeOf 0 = (if thisRemapCell.toBitVec.slt needCell.toBitVec then needCell else thisRemapCell) ∧
      endSt.heap.remapL4SizeOf 1 = srcRemapL4 ∧
      endSt.heap.remapCellSizeOf 1 = srcRemapCell := by
  dsimp only
  let needL4 : UInt32 := if (256 : UInt32).toBitVec.slt srcL4Count.toBitVec then srcL4Count else 256
  let needCell : UInt32 := srcCellCount + 256
  have hneedL4Pos : needL4.toBitVec.slt 0#32 = false := by
    dsimp only [needL4]; split
    · exact Bool.eq_false_iff.mpr (by simpa using hl4)
    · rfl
  have hneedCellPos : needCell.toBitVec.slt 0#32 = false := by
    dsimp only [needCell]
    exact Bool.eq_false_iff.mpr (by simpa using hcell)
  let hp0 : FlatBridgeHeap :=
    { l4CountOf := fun id => if id == 1 then srcL4Count else thisL4Count
      cellCountOf := fun id => if id == 1 then srcCellCount else thisCellCount
      remapL4SizeOf := fun id => if id == 0 then thisRemapL4 else srcRemapL4
      remapCellSizeOf := fun id => if id == 0 then thisRemapCell else srcRemapCell }
  let st0 := initFBState [(0, .ext (.arena 0)), (1, .ext (.arena 1))] hp0
  let locs16 := Jvm.setLocal st0.locals 2 (.i32 needL4)
  let jh16 : Jvm.JvmHeap FlatBridgeExt := { objects := #[.intArray (Array.replicate thisRemapL4.toNat 0)] }
  have h0_16 : ∀ f,
      Jvm.runJvmRes fbHooks (f + 16) FlatHashLifeCellStateKt_ensureScratchFor_prog st0 =
      Jvm.runJvmRes fbHooks f FlatHashLifeCellStateKt_ensureScratchFor_prog
        ⟨16, [.i32 needL4, .i32 thisRemapL4], locs16, jh16, hp0⟩ := by
    intro f
    have hraw :
        Jvm.runJvmRes fbHooks (f + 16) FlatHashLifeCellStateKt_ensureScratchFor_prog st0 =
        Jvm.runJvmRes fbHooks f FlatHashLifeCellStateKt_ensureScratchFor_prog
          ⟨16, [.i32 needL4, .i32 (UInt32.ofNat (Array.replicate thisRemapL4.toNat (0 : UInt32)).size)],
            locs16, jh16, hp0⟩ := rfl
    rw [hraw, Array.size_replicate, UInt32.ofNat_toNat]
  have h21_fin : ∀ (f : Nat) (jh : Jvm.JvmHeap FlatBridgeExt) (rl4Fn : Nat → UInt32),
      rl4Fn 1 = srcRemapL4 →
      ∃ endSt,
        Jvm.runJvmRes fbHooks (f + 20) FlatHashLifeCellStateKt_ensureScratchFor_prog
          ⟨21, [], locs16, jh, { hp0 with remapL4SizeOf := rl4Fn }⟩ =
          some (.unit, endSt) ∧
        endSt.heap.remapL4SizeOf 0 = rl4Fn 0 ∧
        endSt.heap.remapCellSizeOf 0 = (if thisRemapCell.toBitVec.slt needCell.toBitVec then needCell else thisRemapCell) ∧
        endSt.heap.remapL4SizeOf 1 = srcRemapL4 ∧
        endSt.heap.remapCellSizeOf 1 = srcRemapCell := by
    intro f jh rl4Fn hrl4_1
    let hp1 := { hp0 with remapL4SizeOf := rl4Fn }
    let locs30 := Jvm.setLocal locs16 3 (.i32 needCell)
    let jh30 := (jh.alloc (.intArray (Array.replicate thisRemapCell.toNat 0))).2
    have h21_30 :
        Jvm.runJvmRes fbHooks (f + 20) FlatHashLifeCellStateKt_ensureScratchFor_prog ⟨21, [], locs16, jh, hp1⟩ =
        Jvm.runJvmRes fbHooks (f + 11) FlatHashLifeCellStateKt_ensureScratchFor_prog
          ⟨30, [.i32 needCell, .i32 thisRemapCell], locs30, jh30, hp1⟩ := by
      have hraw :
          Jvm.runJvmRes fbHooks (f + 20) FlatHashLifeCellStateKt_ensureScratchFor_prog ⟨21, [], locs16, jh, hp1⟩ =
          Jvm.runJvmRes fbHooks (f + 11) FlatHashLifeCellStateKt_ensureScratchFor_prog
            ⟨30, [.i32 needCell, .i32 (UInt32.ofNat (Array.replicate thisRemapCell.toNat (0 : UInt32)).size)],
              locs30, jh30, hp1⟩ := by
        have h21_28 :
            Jvm.runJvmRes fbHooks (f + 20) FlatHashLifeCellStateKt_ensureScratchFor_prog ⟨21, [], locs16, jh, hp1⟩ =
            Jvm.runJvmRes fbHooks (f + 13) FlatHashLifeCellStateKt_ensureScratchFor_prog
              ⟨28, [.heapRef (jh.alloc (.intArray (Array.replicate thisRemapCell.toNat 0))).1], locs30, jh30, hp1⟩ := rfl
        rw [h21_28]
        have hget : jh30.get? (jh.alloc (.intArray (Array.replicate thisRemapCell.toNat 0))).1 =
            some (.intArray (Array.replicate thisRemapCell.toNat 0)) := by
          cases jh with | mk objs statics =>
          simp [jh30, Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?]
        have hstep28 :
            Jvm.stepInstr fbHooks (.invokestatic "kotlin/UIntArray" "getSize-impl" "([I)I")
              ⟨28, [.heapRef (jh.alloc (.intArray (Array.replicate thisRemapCell.toNat 0))).1], locs30, jh30, hp1⟩ =
            Sum.inl (some ⟨29, [.i32 (UInt32.ofNat (Array.replicate thisRemapCell.toNat (0 : UInt32)).size)],
              locs30, jh30, hp1⟩) :=
          fb_step_getSize_uintArray hget
        rw [fb_runRes_nonbranch (by rfl) rfl hstep28]
        rfl
      rw [hraw, Array.size_replicate, UInt32.ofNat_toNat]
    rw [h21_30]
    have hsleEq : needCell.toBitVec.sle thisRemapCell.toBitVec = !thisRemapCell.toBitVec.slt needCell.toBitVec := by
      rw [BitVec.sle_eq_decide, BitVec.slt_eq_decide]
      by_cases h : thisRemapCell.toBitVec.toInt < needCell.toBitVec.toInt <;> simp [h] <;> omega
    rw [Jvm.runJvmRes]
    dsimp only [FlatHashLifeCellStateKt_ensureScratchFor_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
    rw [hsleEq]
    cases hcmp : thisRemapCell.toBitVec.slt needCell.toBitVec
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact ⟨_, rfl, rfl, rfl, hrl4_1, rfl⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change ∃ endSt, Jvm.runJvmRes fbHooks (f + 10) FlatHashLifeCellStateKt_ensureScratchFor_prog
          ⟨31, [], locs30, jh30, hp1⟩ = some (.unit, endSt) ∧ _
      have h31_33 :
          Jvm.runJvmRes fbHooks (f + 10) FlatHashLifeCellStateKt_ensureScratchFor_prog ⟨31, [], locs30, jh30, hp1⟩ =
          Jvm.runJvmRes fbHooks (f + 8) FlatHashLifeCellStateKt_ensureScratchFor_prog
            ⟨33, [.i32 needCell, .ext (.arena 0)], locs30, jh30, hp1⟩ := rfl
      rw [h31_33]
      let jh34 := (jh30.alloc (.intArray (Array.replicate needCell.toNat 0))).2
      let arrAddr34 := (jh30.alloc (.intArray (Array.replicate needCell.toNat 0))).1
      have hstep33 :
          Jvm.stepInstr fbHooks (.invokestatic "kotlin/UIntArray" "constructor-impl" "(I)[I")
            ⟨33, [.i32 needCell, .ext (.arena 0)], locs30, jh30, hp1⟩ =
          Sum.inl (some ⟨34, [.heapRef arrAddr34, .ext (.arena 0)], locs30, jh34, hp1⟩) :=
        fb_step_new_uintArray hneedCellPos
      rw [fb_runRes_nonbranch (by rfl) rfl hstep33]
      have hget34 : jh34.get? arrAddr34 = some (.intArray (Array.replicate needCell.toNat 0)) := by
        cases jh30 with | mk objs statics =>
        simp [jh34, arrAddr34, Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?]
      have hstep34 :
          Jvm.stepInstr fbHooks (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "setRemapCell--ajY-9A" "([I)V")
            ⟨34, [.heapRef arrAddr34, .ext (.arena 0)], locs30, jh34, hp1⟩ =
          Sum.inl (some ⟨35, [], locs30, jh34,
            { hp1 with remapCellSizeOf := fbUpdateArenaU32 hp1.remapCellSizeOf 0 needCell }⟩) := by
        simpa [Array.size_replicate, UInt32.ofNat_toNat] using
          fb_step_setRemapCell (pc := 34) (arId := 0) (stk := []) (ls := locs30) (hp := hp1) hget34
      rw [fb_runRes_nonbranch (by rfl) rfl hstep34]
      exact ⟨_, rfl, rfl, rfl, hrl4_1, rfl⟩
  change ∃ endSt, Jvm.runJvmRes fbHooks 60 FlatHashLifeCellStateKt_ensureScratchFor_prog st0 = some (.unit, endSt) ∧ _
  rw [show (60 : Nat) = 44 + 16 by omega, h0_16]
  have hsleL4 : needL4.toBitVec.sle thisRemapL4.toBitVec = !thisRemapL4.toBitVec.slt needL4.toBitVec := by
    rw [BitVec.sle_eq_decide, BitVec.slt_eq_decide]
    by_cases h : thisRemapL4.toBitVec.toInt < needL4.toBitVec.toInt <;> simp [h] <;> omega
  rw [Jvm.runJvmRes]
  dsimp only [FlatHashLifeCellStateKt_ensureScratchFor_prog, Jvm.stepInstr,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
  rw [hsleL4]
  cases hcmpL4 : thisRemapL4.toBitVec.slt needL4.toBitVec
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    exact h21_fin 23 jh16 hp0.remapL4SizeOf rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change ∃ endSt, Jvm.runJvmRes fbHooks 43 FlatHashLifeCellStateKt_ensureScratchFor_prog
        ⟨17, [], locs16, jh16, hp0⟩ = some (.unit, endSt) ∧ _
    have h17_19 :
        Jvm.runJvmRes fbHooks 43 FlatHashLifeCellStateKt_ensureScratchFor_prog ⟨17, [], locs16, jh16, hp0⟩ =
        Jvm.runJvmRes fbHooks 41 FlatHashLifeCellStateKt_ensureScratchFor_prog
          ⟨19, [.i32 needL4, .ext (.arena 0)], locs16, jh16, hp0⟩ := rfl
    rw [h17_19]
    let jh20 := (jh16.alloc (.intArray (Array.replicate needL4.toNat 0))).2
    have hstep19 :
        Jvm.stepInstr fbHooks (.invokestatic "kotlin/UIntArray" "constructor-impl" "(I)[I")
          ⟨19, [.i32 needL4, .ext (.arena 0)], locs16, jh16, hp0⟩ =
        Sum.inl (some ⟨20, [.heapRef 1, .ext (.arena 0)], locs16, jh20, hp0⟩) :=
      fb_step_new_uintArray hneedL4Pos
    rw [fb_runRes_nonbranch (by rfl) rfl hstep19]
    have hstep20 :
        Jvm.stepInstr fbHooks (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "setRemapL4--ajY-9A" "([I)V")
          ⟨20, [.heapRef 1, .ext (.arena 0)], locs16, jh20, hp0⟩ =
        Sum.inl (some ⟨21, [], locs16, jh20,
          { hp0 with remapL4SizeOf := fbUpdateArenaU32 hp0.remapL4SizeOf 0 needL4 }⟩) := by
      have hget20 : jh20.get? 1 = some (.intArray (Array.replicate needL4.toNat 0)) := by
        simp [jh20, jh16, Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?]
      simpa [Array.size_replicate, UInt32.ofNat_toNat] using
        fb_step_setRemapL4 (pc := 20) (arId := 0) (stk := []) (ls := locs16) (hp := hp0) hget20
    rw [fb_runRes_nonbranch (by rfl) rfl hstep20]
    exact h21_fin 19 jh20 (fbUpdateArenaU32 hp0.remapL4SizeOf 0 needL4) rfl

theorem flat_ensureScratchFor_grows_equiv :
    ∃ endSt,
      Jvm.runJvmRes fbHooks 60 FlatHashLifeCellStateKt_ensureScratchFor_prog
        (initFBState [(0, .ext (.arena 0)), (1, .ext (.arena 1))]
          { l4CountOf := fun id => if id == 1 then 500 else 10
            cellCountOf := fun id => if id == 1 then 300 else 10
            remapL4SizeOf := fun id => if id == 0 then 256 else 999
            remapCellSizeOf := fun id => if id == 0 then 256 else 888 }) =
        some (.unit, endSt) ∧
      endSt.heap.remapL4SizeOf 0 = 500 ∧
      endSt.heap.remapCellSizeOf 0 = 556 ∧
      endSt.heap.remapL4SizeOf 1 = 999 ∧
      endSt.heap.remapCellSizeOf 1 = 888 :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem flat_ensureScratchFor_noGrow_equiv :
    ∃ endSt,
      Jvm.runJvmRes fbHooks 60 FlatHashLifeCellStateKt_ensureScratchFor_prog
        (initFBState [(0, .ext (.arena 0)), (1, .ext (.arena 1))]
          { l4CountOf := fun id => if id == 1 then 100 else 999
            cellCountOf := fun id => if id == 1 then 100 else 999
            remapL4SizeOf := fun id => if id == 0 then 512 else 77
            remapCellSizeOf := fun id => if id == 0 then 512 else 66 }) =
        some (.unit, endSt) ∧
      endSt.heap.remapL4SizeOf 0 = 512 ∧
      endSt.heap.remapCellSizeOf 0 = 512 ∧
      endSt.heap.remapL4SizeOf 1 = 77 ∧
      endSt.heap.remapCellSizeOf 1 = 66 :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem flat_cellKeyOf_equiv (off : UInt64) :
    Jvm.runJvm fbHooks 30 FlatHashLifeCellStateKt_cellKeyOf_prog
      (initFBState [(0, .i64 off)]) = some (.i64 (cellKeyOfModel off)) := by
  have hstep :
      Jvm.runJvm fbHooks 30 FlatHashLifeCellStateKt_cellKeyOf_prog
        (initFBState [(0, .i64 off)]) =
      some (.i64 ((UInt64.ofBitVec ((unpackIntOffsetX off).toBitVec.signExtend 64) + flatKeyBias) <<< 32 |||
        (UInt64.ofBitVec ((unpackIntOffsetY off).toBitVec.signExtend 64) + flatKeyBias))) := rfl
  rw [hstep]
  have hsext : ∀ x : UInt32, UInt64.ofBitVec (x.toBitVec.signExtend 64) = sext32To64 x := by
    intro x; unfold sext32To64; cases x with | ofBitVec xb =>
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq
    change (xb.signExtend 64).toInt = (BitVec.ofInt 64 xb.toInt).toInt
    rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, Int.bmod_def]
    have hlo : -(2 ^ (32 - 1) : Int) ≤ xb.toInt := BitVec.le_toInt xb
    have hhi : xb.toInt < 2 ^ (32 - 1) := @BitVec.toInt_lt 32 xb
    omega
  rw [hsext, hsext]
  rfl

theorem flat_keyCoordinate_equiv (bits : UInt64) :
    Jvm.runJvm fbHooks 15 FlatHashLifeCellStateKt_keyCoordinate_prog
      (initFBState [(0, .i64 bits)]) = some (.i32 (keyCoordinateModel bits)) := rfl

theorem flat_keyCell_equiv (key : UInt64) :
    Jvm.runJvm fbHooks 45 FlatHashLifeCellStateKt_keyCell_prog
      (initFBState [(0, .i64 key)]) = some (.i64 (keyCellModel key)) := by
  have hstep :
      Jvm.runJvm fbHooks 45 FlatHashLifeCellStateKt_keyCell_prog
        (initFBState [(0, .i64 key)]) =
      some (.i64 (UInt64.ofBitVec ((keyCoordinateModel (key >>> 32)).toBitVec.signExtend 64) <<< 32 |||
        (UInt64.ofBitVec ((keyCoordinateModel (key &&& 4294967295)).toBitVec.signExtend 64) &&& 4294967295))) := rfl
  rw [hstep]
  unfold keyCellModel packIntOffset
  rw [i2l_shl32, i2l_and_low32, u32_toUInt64_and_low32]

theorem flat_access_keyCell_equiv (key : UInt64) :
    Jvm.runJvm fbHooks 10 FlatHashLifeCellStateKt_access_keyCell_prog
      (initFBState [(0, .i64 key)]) = some (.i64 (keyCellModel key)) := rfl

theorem flat_access_emitsPastX_and_Y_equiv (arId cid : Nat) (done : Bool)
    (pxFn pyFn : Nat → Bool → Nat → Bool) :
    Jvm.runJvm fbHooks 10 FlatHashLifeCellStateKt_access_emitsAnyCellPastX_prog
      (initFBState [(0, .ext (.arena arId)), (1, .ext (.cursorStack done cid))] { emitsPastXFn := pxFn }) =
      some (.i32 (if pxFn arId done cid then 1 else 0)) ∧
    Jvm.runJvm fbHooks 10 FlatHashLifeCellStateKt_access_emitsAnyCellPastY_prog
      (initFBState [(0, .ext (.arena arId)), (1, .ext (.cursorStack done cid))] { emitsPastYFn := pyFn }) =
      some (.i32 (if pyFn arId done cid then 1 else 0)) := by
  constructor
  · exact Jvm.runJvm_of_runJvmValFast0 fbHooks fb_iteZero fb_iteNonZero _ _ _ _ rfl rfl
  · exact Jvm.runJvm_of_runJvmValFast0 fbHooks fb_iteZero fb_iteNonZero _ _ _ _ rfl rfl

abbrev fbLcmp (a b : UInt64) : UInt32 :=
  if a == b then 0 else if a.toBitVec.slt b.toBitVec then 4294967295 else 1

theorem fbLcmp_zero_ne_zero {m : UInt64} (hne : m ≠ 0) : fbLcmp m 0 ≠ 0 := by
  have hbeq : (m == 0) = false := beq_false_of_ne hne
  unfold fbLcmp
  by_cases hlt : m.toBitVec.slt 0#64 <;> simp [hbeq, hlt]

theorem fb_isZero_i32 (x : UInt32) : fbHooks.isZero? (.i32 x) = some (x == 0) := rfl

private theorem fb_emitsPast_tail (prog : List Jvm.JvmInstr) (m bits x0 y0 : UInt64)
    (locs : Nat → FBVal) (hp : FlatBridgeHeap)
    (hl2 : locs 2 = .heapRef 0) (hl72 : locs 72 = .i64 m)
    (hd11 : prog.drop 11 = .ifne 844 :: .aload 2 ::
      .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt" "f_Algorithm_cellCursorDone" "(Ljava/lang/Object;)Z" ::
      .ifne 844 :: prog.drop 15)
    (hd844 : prog.drop 844 = [.lload 72, .lconst 0, .lcmp, .ifeq 850, .iconst 1, .goto 851, .iconst 0, .ireturn])
    (hd850 : prog.drop 850 = [.iconst 0, .ireturn])
    (hd851 : prog.drop 851 = [.ireturn]) :
    let jh : Jvm.JvmHeap FlatBridgeExt := { objects := #[
      .objArray "java/lang/Object" #[.boxedInt 0],
      .objArray "java/lang/Object" #[.boxedInt 1, .ext (.leafFrame bits x0 y0), .heapRef 0]
    ] }
    Jvm.runJvmValFast fbHooks 17 prog 11 (prog.drop 11) ⟨11, [.i32 (fbLcmp m 0)], locs, jh, hp⟩ =
      some (.i32 (if m != 0 then 1 else 0)) := by
  dsimp only
  let jh : Jvm.JvmHeap FlatBridgeExt := { objects := #[
    .objArray "java/lang/Object" #[.boxedInt 0],
    .objArray "java/lang/Object" #[.boxedInt 1, .ext (.leafFrame bits x0 y0), .heapRef 0]
  ] }
  have h844 : ∀ s, (s = 16 ∨ s = 13) →
      Jvm.runJvmValFast fbHooks s prog 844 (prog.drop 844) ⟨844, [], locs, jh, hp⟩ =
        some (.i32 (if fbLcmp m 0 == 0 then 0 else 1)) := by
    rintro _ (rfl | rfl) <;> (
      rw [hd844, Jvm.runJvmValFast_step_nonbranch fbHooks _ prog 844 _ _ _ rfl (by simp), fb_step_lload hl72]
      dsimp only [↓reduceIte]
      rw [Jvm.runJvmValFast_step_nonbranch fbHooks _ prog 845 _ _ _ rfl (by simp)]
      have hs2 : Jvm.stepInstr fbHooks (.lconst 0) ⟨845, [.i64 m], locs, jh, hp⟩ =
          Sum.inl (some ⟨846, [.i64 0, .i64 m], locs, jh, hp⟩) := rfl
      rw [hs2]; dsimp only [↓reduceIte]
      rw [Jvm.runJvmValFast_step_nonbranch fbHooks _ prog 846 _ _ _ rfl (by simp)]
      have hs3 : Jvm.stepInstr fbHooks .lcmp ⟨846, [.i64 0, .i64 m], locs, jh, hp⟩ =
          Sum.inl (some ⟨847, [.i32 (fbLcmp m 0)], locs, jh, hp⟩) := rfl
      rw [hs3]; dsimp only [↓reduceIte]
      rw [Jvm.runJvmValFast_at_branch_cons fbHooks _ prog 847 _ _ _ rfl]
      simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32]
      cases (fbLcmp m 0 == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Jvm.runJvmValFast_step_nonbranch fbHooks _ prog 848 _ _ _ rfl (by simp)]
        have hs5 : Jvm.stepInstr fbHooks (.iconst 1) ⟨848, [], locs, jh, hp⟩ =
            Sum.inl (some ⟨849, [.i32 1], locs, jh, hp⟩) := rfl
        rw [hs5]; dsimp only [↓reduceIte]
        rw [Jvm.runJvmValFast_at_branch_cons fbHooks _ prog 849 _ _ _ rfl]
        simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch]
        rw [hd851, Jvm.runJvmValFast_step_nonbranch fbHooks _ prog 851 _ _ _ rfl (by simp)]
        rfl
      · simp only [↓reduceIte, hd850]
        rw [Jvm.runJvmValFast_step_nonbranch fbHooks _ prog 850 _ _ _ rfl (by simp)]
        have hs7 : Jvm.stepInstr fbHooks (.iconst 0) ⟨850, [], locs, jh, hp⟩ =
            Sum.inl (some ⟨851, [.i32 0], locs, jh, hp⟩) := rfl
        rw [hs7]; dsimp only [↓reduceIte]
        rw [Jvm.runJvmValFast_step_nonbranch fbHooks _ prog 851 _ _ _ rfl (by simp)]
        rfl)
  rw [hd11, Jvm.runJvmValFast_at_branch_cons fbHooks 16 prog 11 _ _ _ rfl]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32]
  have h12 :
      Jvm.runJvmValFast fbHooks 16 prog 12 (.aload 2 ::
        .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt" "f_Algorithm_cellCursorDone" "(Ljava/lang/Object;)Z" ::
        .ifne 844 :: prog.drop 15) ⟨12, [], locs, jh, hp⟩ =
      some (.i32 (if fbLcmp m 0 == 0 then 0 else 1)) := by
    rw [Jvm.runJvmValFast_step_nonbranch fbHooks 15 prog 12 _ _ _ rfl (by simp), fb_step_aload hl2]
    dsimp only [↓reduceIte]
    have hcd : Jvm.stepInstr fbHooks
        (.invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt" "f_Algorithm_cellCursorDone" "(Ljava/lang/Object;)Z")
        ⟨13, [.heapRef 0], locs, jh, hp⟩ =
        Sum.inl (some ⟨14, [.i32 1], locs, jh, hp⟩) := rfl
    rw [Jvm.runJvmValFast_step_nonbranch fbHooks 14 prog 13 _ _ _ rfl (by simp), hcd]
    dsimp only [↓reduceIte]
    rw [Jvm.runJvmValFast_at_branch_cons fbHooks 13 prog 14 _ _ _ rfl]
    simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32]
    simpa using h844 13 (Or.inr rfl)
  rw [h12, h844 16 (Or.inl rfl)]
  by_cases hm : m = 0
  · subst hm; rfl
  · have hcmp := fbLcmp_zero_ne_zero hm
    simp [bne_iff_ne.mpr hm, beq_false_of_ne hcmp]

theorem flat_emitsAnyCellPastX_equiv (arId : Nat) (bits x0 y0 : UInt64)
    (maskFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt64) :
    let jhDone : Jvm.JvmHeap FlatBridgeExt := { objects := #[.objArray "java/lang/Object" #[.boxedInt 0]] }
    let jhLeaf : Jvm.JvmHeap FlatBridgeExt := { objects := #[
      .objArray "java/lang/Object" #[.boxedInt 0],
      .objArray "java/lang/Object" #[.boxedInt 1, .ext (.leafFrame bits x0 y0), .heapRef 0]
    ] }
    let m := maskFn bits x0 y0 2147483648 9223372036854775808 9223372036854775807 9223372036854775807 0
    Jvm.runJvm fbHooks 40 FlatHashLifeCellStateKt_emitsAnyCellPastX_prog
      (initFBState [(0, .ext (.arena arId)), (1, .heapRef 0)] { leafRowMaskFn := maskFn } jhDone) =
      some (.i32 0) ∧
    Jvm.runJvm fbHooks 120 FlatHashLifeCellStateKt_emitsAnyCellPastX_prog
      (initFBState [(0, .ext (.arena arId)), (1, .heapRef 1)] { leafRowMaskFn := maskFn } jhLeaf) =
      some (.i32 (if m != 0 then 1 else 0)) := by
  dsimp only
  refine ⟨Jvm.runJvm_of_runJvmValFast0 fbHooks fb_iteZero fb_iteNonZero _ _ _ _ rfl rfl, ?_⟩
  let m := maskFn bits x0 y0 2147483648 9223372036854775808 9223372036854775807 9223372036854775807 0
  let jhLeaf : Jvm.JvmHeap FlatBridgeExt := { objects := #[
    .objArray "java/lang/Object" #[.boxedInt 0],
    .objArray "java/lang/Object" #[.boxedInt 1, .ext (.leafFrame bits x0 y0), .heapRef 0]
  ] }
  let hp : FlatBridgeHeap := { leafRowMaskFn := maskFn }
  let st0 := initFBState [(0, .ext (.arena arId)), (1, .heapRef 1)] hp jhLeaf
  let locs11 : Nat → FBVal :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal
        st0.locals
        2 .null) 2 (.heapRef 1)) 72 (.i64 0)) 72 (.i64 0))
        3 (.ext (.arena arId))) 4 (.heapRef 1)) 5 (.i32 0))
        14 (.ext (.leafFrame bits x0 y0))) 15 (.heapRef 0)) 16 (.ext (.leafFrame bits x0 y0)))
        64 (.i64 bits)) 66 (.i64 x0)) 68 (.i64 y0)) 70 (.i64 m))
        47 (.heapRef 0)) 48 (.i64 m)) 50 (.i32 0))
        72 (.i64 m)) 2 (.heapRef 0)
  apply Jvm.runJvm_of_runJvmValFast0 fbHooks fb_iteZero fb_iteNonZero _ _ _ _ rfl
  have h1 (k : Nat) :
      Jvm.runJvmValFast fbHooks (k + 103) FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 0
        FlatHashLifeCellStateKt_emitsAnyCellPastX_prog st0 =
      Jvm.runJvmValFast fbHooks k FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 11
        (FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 11)
        ⟨11, [.i32 (fbLcmp m 0)], locs11, jhLeaf, hp⟩ := rfl
  rw [show (120 : Nat) = 17 + 103 from rfl, h1 17]
  exact fb_emitsPast_tail FlatHashLifeCellStateKt_emitsAnyCellPastX_prog m bits x0 y0 locs11 hp
    rfl rfl rfl rfl rfl rfl

theorem flat_emitsAnyCellPastY_equiv (arId : Nat) (bits x0 y0 : UInt64)
    (maskFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt64) :
    let jhDone : Jvm.JvmHeap FlatBridgeExt := { objects := #[.objArray "java/lang/Object" #[.boxedInt 0]] }
    let jhLeaf : Jvm.JvmHeap FlatBridgeExt := { objects := #[
      .objArray "java/lang/Object" #[.boxedInt 0],
      .objArray "java/lang/Object" #[.boxedInt 1, .ext (.leafFrame bits x0 y0), .heapRef 0]
    ] }
    let m := maskFn bits x0 y0 9223372036854775808 2147483648 9223372036854775807 9223372036854775807 0
    Jvm.runJvm fbHooks 40 FlatHashLifeCellStateKt_emitsAnyCellPastY_prog
      (initFBState [(0, .ext (.arena arId)), (1, .heapRef 0)] { leafRowMaskFn := maskFn } jhDone) =
      some (.i32 0) ∧
    Jvm.runJvm fbHooks 120 FlatHashLifeCellStateKt_emitsAnyCellPastY_prog
      (initFBState [(0, .ext (.arena arId)), (1, .heapRef 1)] { leafRowMaskFn := maskFn } jhLeaf) =
      some (.i32 (if m != 0 then 1 else 0)) := by
  dsimp only
  refine ⟨Jvm.runJvm_of_runJvmValFast0 fbHooks fb_iteZero fb_iteNonZero _ _ _ _ rfl rfl, ?_⟩
  let m := maskFn bits x0 y0 9223372036854775808 2147483648 9223372036854775807 9223372036854775807 0
  let jhLeaf : Jvm.JvmHeap FlatBridgeExt := { objects := #[
    .objArray "java/lang/Object" #[.boxedInt 0],
    .objArray "java/lang/Object" #[.boxedInt 1, .ext (.leafFrame bits x0 y0), .heapRef 0]
  ] }
  let hp : FlatBridgeHeap := { leafRowMaskFn := maskFn }
  let st0 := initFBState [(0, .ext (.arena arId)), (1, .heapRef 1)] hp jhLeaf
  let locs11 : Nat → FBVal :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal
        st0.locals
        2 .null) 2 (.heapRef 1)) 72 (.i64 0)) 72 (.i64 0))
        3 (.ext (.arena arId))) 4 (.heapRef 1)) 5 (.i32 0))
        14 (.ext (.leafFrame bits x0 y0))) 15 (.heapRef 0)) 16 (.ext (.leafFrame bits x0 y0)))
        64 (.i64 bits)) 66 (.i64 x0)) 68 (.i64 y0)) 70 (.i64 m))
        47 (.heapRef 0)) 48 (.i64 m)) 50 (.i32 0))
        72 (.i64 m)) 2 (.heapRef 0)
  apply Jvm.runJvm_of_runJvmValFast0 fbHooks fb_iteZero fb_iteNonZero _ _ _ _ rfl
  have h1 (k : Nat) :
      Jvm.runJvmValFast fbHooks (k + 103) FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 0
        FlatHashLifeCellStateKt_emitsAnyCellPastY_prog st0 =
      Jvm.runJvmValFast fbHooks k FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 11
        (FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 11)
        ⟨11, [.i32 (fbLcmp m 0)], locs11, jhLeaf, hp⟩ := rfl
  rw [show (120 : Nat) = 17 + 103 from rfl, h1 17]
  exact fb_emitsPast_tail FlatHashLifeCellStateKt_emitsAnyCellPastY_prog m bits x0 y0 locs11 hp
    rfl rfl rfl rfl rfl rfl

theorem flat_buildQuadtreeBottomUp_maxSize_throws :
    Jvm.runJvm fbHooks 40 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
      (initFBState [(0, .ext (.cellState [] (some 2147483647))), (1, .ext (.arena 0))]) = none := rfl

theorem flat_buildQuadtreeBottomUp_empty_equiv (arId : Nat)
    (dagFn : Nat → UInt64 → FlatBridgeExt → Option (UInt64 × UInt32)) :
    let expected : FBVal :=
      match dagFn arId 0 (.macroCell 0) with
      | some (outOff, rid) => .ext (.pairVal (.boxedOffset outOff) (.boxedUInt rid))
      | none => .null
    ∃ endSt,
      Jvm.runJvmRes fbHooks 180 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
        (initFBState [(0, .ext (.cellState [] none)), (1, .ext (.arena arId))] { internDagFn := dagFn }) =
      some (expected, endSt) := by
  dsimp only
  let rawOff : UInt64 :=
    UInt64.ofBitVec ((keyCoordinateModel flatKeyBias).toBitVec.signExtend 64) <<< 32 |||
      (keyCoordinateModel flatKeyBias).toUInt64
  have hstep :
      ∃ endSt,
        Jvm.runJvmResFast fbHooks 180 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          0 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          (initFBState [(0, .ext (.cellState [] none)), (1, .ext (.arena arId))] { internDagFn := dagFn }) =
        some ((match dagFn arId rawOff (.macroCell 0) with
          | some (outOff, rid) => .ext (.pairVal (.boxedOffset outOff) (.boxedUInt rid))
          | none => .null), endSt) :=
    ⟨_, rfl⟩
  obtain ⟨endSt, hfast⟩ := hstep
  have hrun := Jvm.runJvmRes_of_runJvmResFast0 fbHooks 180 _ _ _ rfl hfast
  have hoff : rawOff = 0 := by dsimp only [rawOff]; rw [i2l_shl32]; rfl
  refine ⟨endSt, ?_⟩
  rw [hrun, hoff]

private theorem runJvmRes_invokestatic {Ext Heap : Type} (H : Jvm.JvmHooks Ext Heap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap) (cls m desc : String)
    (hpc : prog[st.pc]? = some (.invokestatic cls m desc))
    (hstep : Jvm.stepInvokeStaticGeneric H st cls m desc = .inl (some st')) :
    Jvm.runJvmRes H (fuel + 1) prog st = Jvm.runJvmRes H fuel prog st' := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hpc]
  change (match Jvm.stepInvokeStaticGeneric H st cls m desc with
    | Sum.inl (some st') => Jvm.runJvmRes H fuel prog st'
    | Sum.inl none => none
    | Sum.inr (some res) => some (res, st)
    | Sum.inr none => none) = Jvm.runJvmRes H fuel prog st'
  rw [hstep]

private theorem runJvmRes_invokevirtual {Ext Heap : Type} (H : Jvm.JvmHooks Ext Heap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap) (cls m desc : String)
    (hpc : prog[st.pc]? = some (.invokevirtual cls m desc))
    (hstep : Jvm.stepInvokeVirtualGeneric H st cls m desc = .inl (some st')) :
    Jvm.runJvmRes H (fuel + 1) prog st = Jvm.runJvmRes H fuel prog st' := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hpc]
  change (match Jvm.stepInvokeVirtualGeneric H st cls m desc with
    | Sum.inl (some st') => Jvm.runJvmRes H fuel prog st'
    | Sum.inl none => none
    | Sum.inr (some res) => some (res, st)
    | Sum.inr none => none) = Jvm.runJvmRes H fuel prog st'
  rw [hstep]

private theorem runJvmRes_if_acmpne_eq {Ext Heap : Type} (H : Jvm.JvmHooks Ext Heap) (fuel target : Nat)
    (prog : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap) (a b : Jvm.JvmVal Ext) (rest : List (Jvm.JvmVal Ext))
    (hpc : prog[st.pc]? = some (.if_acmpne target))
    (hstk : st.stack = b :: a :: rest)
    (heq : Jvm.JvmVal.refEq? H.beqRefExt a b H.extDisjointFromHeap = some true) :
    Jvm.runJvmRes H (fuel + 1) prog st = Jvm.runJvmRes H fuel prog { st with pc := st.pc + 1, stack := rest } := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hpc]
  dsimp only
  rw [hstk]
  dsimp only
  rw [heq]

private theorem runJvmRes_if_acmpne_ne {Ext Heap : Type} (H : Jvm.JvmHooks Ext Heap) (fuel target : Nat)
    (prog : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap) (a b : Jvm.JvmVal Ext) (rest : List (Jvm.JvmVal Ext))
    (hpc : prog[st.pc]? = some (.if_acmpne target))
    (hstk : st.stack = b :: a :: rest)
    (hne : Jvm.JvmVal.refEq? H.beqRefExt a b H.extDisjointFromHeap = some false) :
    Jvm.runJvmRes H (fuel + 1) prog st = Jvm.runJvmRes H fuel prog { st with pc := target, stack := rest } := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hpc]
  dsimp only
  rw [hstk]
  dsimp only
  rw [hne]

private theorem runJvmRes_if_icmpeq_ne {Ext Heap : Type} (H : Jvm.JvmHooks Ext Heap) (fuel target : Nat)
    (prog : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap) (a b : UInt32) (rest : List (Jvm.JvmVal Ext))
    (hpc : prog[st.pc]? = some (.if_icmpeq target))
    (hstk : st.stack = .i32 b :: .i32 a :: rest)
    (hne : (a == b) = false) :
    Jvm.runJvmRes H (fuel + 1) prog st = Jvm.runJvmRes H fuel prog { st with pc := st.pc + 1, stack := rest } := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hpc]
  dsimp only
  rw [hstk]
  dsimp only [Jvm.JvmVal.asI32?]
  rw [hne]
  rfl

theorem flat_buildQuadtreeBottomUp_nonEmpty_equiv
    (arId : Nat) (c1 c2 : UInt64)
    (cellsFn : Array UInt64 → UInt64 × UInt64 × Nat)
    (dagFn : Nat → UInt64 → FlatBridgeExt → Option (UInt64 × UInt32)) :
    let res := cellsFn #[cellKeyOfModel c1, cellKeyOfModel c2]
    let cornerOff := packIntOffset (keyCoordinateModel res.1) (keyCoordinateModel res.2.1)
    let expected : FBVal :=
      match dagFn arId cornerOff (.macroCell res.2.2) with
      | some (outOff, rid) => .ext (.pairVal (.boxedOffset outOff) (.boxedUInt rid))
      | none => .null
    ∃ endSt,
      Jvm.runJvmRes fbHooks 240 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
        (initFBState [(0, .ext (.cellState [c1, c2] none)), (1, .ext (.arena arId))]
          { internDagFn := dagFn, cellsToMacroCellFn := cellsFn }) =
        some (expected, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.longArray #[cellKeyOfModel c1, cellKeyOfModel c2]) := by
  dsimp only
  let res := cellsFn #[cellKeyOfModel c1, cellKeyOfModel c2]
  let rawOff := UInt64.ofBitVec ((keyCoordinateModel res.1).toBitVec.signExtend 64) <<< 32 |||
    (keyCoordinateModel res.2.1).toUInt64
  have hstep :
      ∃ endSt,
        Jvm.runJvmResFast fbHooks 240 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          0 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          (initFBState [(0, .ext (.cellState [c1, c2] none)), (1, .ext (.arena arId))]
            { internDagFn := dagFn, cellsToMacroCellFn := cellsFn }) =
          some ((match dagFn arId rawOff (.macroCell res.2.2) with
            | some (outOff, rid) => .ext (.pairVal (.boxedOffset outOff) (.boxedUInt rid))
            | none => .null), endSt) ∧
        endSt.jvmHeap.get? 0 = some (.longArray #[cellKeyOfModel c1, cellKeyOfModel c2]) :=
    ⟨_, rfl, rfl⟩
  obtain ⟨endSt, hfast, harr⟩ := hstep
  have hrun := Jvm.runJvmRes_of_runJvmResFast0 fbHooks 240 _ _ _ rfl hfast
  have hoff : rawOff = packIntOffset (keyCoordinateModel res.1) (keyCoordinateModel res.2.1) := by
    dsimp only [rawOff]; unfold packIntOffset; rw [i2l_shl32, u32_toUInt64_and_low32]
  refine ⟨endSt, ?_, harr⟩
  rw [hrun, hoff]

theorem flat_internMacroCellDag_level4_ok_equiv (arId : Nat) (off nw ne sw se : UInt64)
    (impFn : Nat → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 × UInt32 × UInt32)
    (hvalid : (impFn arId (unpackIntOffsetX off) (unpackIntOffsetY off) nw ne sw se).2.2 ≠ 4294967295) :
    let out := impFn arId (unpackIntOffsetX off) (unpackIntOffsetY off) nw ne sw se
    Jvm.runJvm fbHooks 180 FlatHashLifeCellStateKt_internMacroCellDag_prog
      (initFBState [(0, .ext (.hashLifeState off (.level4 nw ne sw se))), (1, .ext (.arena arId))]
        { importLevel4Fn := impFn }) =
    some (.ext (.pairVal (.boxedOffset (packIntOffset out.1 out.2.1)) (.boxedUInt out.2.2))) := by
  dsimp only
  let out := impFn arId (unpackIntOffsetX off) (unpackIntOffsetY off) nw ne sw se
  have hne : (out.2.2 == 4294967295) = false := beq_false_of_ne hvalid
  let hp : FlatBridgeHeap := { importLevel4Fn := impFn }
  let st0 := initFBState [(0, .ext (.hashLifeState off (.level4 nw ne sw se))), (1, .ext (.arena arId))] hp
  let locs55 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
    2 (.ext (.level4 nw ne sw se)))
    3 (.ext (.pairVal (.boxedInt out.1) (.pairVal (.boxedInt out.2.1) (.boxedUInt out.2.2)))))
    4 (.i32 out.1))
    5 (.ext (.pairVal (.boxedInt out.2.1) (.boxedUInt out.2.2))))
    6 (.i32 out.2.1))
    7 (.i32 out.2.2)
  let st55 : FBState := { pc := 55, stack := [.i32 4294967295, .i32 out.2.2], locals := locs55, jvmHeap := {}, heap := hp }
  have hpre (k : Nat) :
      Jvm.runJvmRes fbHooks (k + 55) FlatHashLifeCellStateKt_internMacroCellDag_prog st0 =
      Jvm.runJvmRes fbHooks k FlatHashLifeCellStateKt_internMacroCellDag_prog st55 := rfl
  have hbr :
      Jvm.runJvmRes fbHooks 125 FlatHashLifeCellStateKt_internMacroCellDag_prog st55 =
      Jvm.runJvmRes fbHooks 124 FlatHashLifeCellStateKt_internMacroCellDag_prog
        { st55 with pc := 56, stack := [] } :=
    runJvmRes_if_icmpeq_ne fbHooks 124 83 FlatHashLifeCellStateKt_internMacroCellDag_prog st55
      out.2.2 4294967295 [] rfl rfl hne
  have htail :
      ∃ endSt,
        Jvm.runJvmRes fbHooks 124 FlatHashLifeCellStateKt_internMacroCellDag_prog
          { st55 with pc := 56, stack := [] } =
        some (.ext (.pairVal (.boxedOffset
          (UInt64.ofBitVec (out.1.toBitVec.signExtend 64) <<< 32 |||
            (UInt64.ofBitVec (out.2.1.toBitVec.signExtend 64) &&& 4294967295)))
          (.boxedUInt out.2.2)), endSt) := ⟨_, rfl⟩
  obtain ⟨endSt, hres⟩ := htail
  rw [fb_runJvm_eq_runJvmRes]
  change (Jvm.runJvmRes fbHooks (125 + 55) FlatHashLifeCellStateKt_internMacroCellDag_prog st0).map Prod.fst = _
  rw [hpre 125, hbr, hres]
  dsimp only [Option.map]
  unfold packIntOffset
  rw [i2l_shl32, i2l_and_low32, u32_toUInt64_and_low32]

theorem flat_internMacroCellDag_level4_overflow_and_throws_equiv (arId : Nat) (off nw ne sw se : UInt64) :
    let impUncomp := fun _ _ _ _ _ _ _ => ((0 : UInt32), (0 : UInt32), (4294967295 : UInt32))
    Jvm.runJvm fbHooks 180 FlatHashLifeCellStateKt_internMacroCellDag_prog
      (initFBState [(0, .ext (.hashLifeState off (.level4 nw ne sw se))), (1, .ext (.arena arId))]
        { importLevel4Fn := impUncomp, overflowOf := fun id => if id == arId then 1 else 0 }) =
      some .null ∧
    Jvm.runJvm fbHooks 180 FlatHashLifeCellStateKt_internMacroCellDag_prog
      (initFBState [(0, .ext (.hashLifeState off (.level4 nw ne sw se))), (1, .ext (.arena arId))]
        { importLevel4Fn := impUncomp, overflowOf := fun _ => 0 }) =
      none := by
  dsimp only
  refine ⟨?_, ?_⟩
  · let impUncomp : Nat → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 × UInt32 × UInt32 :=
      fun _ _ _ _ _ _ _ => (0, 0, 4294967295)
    let hp : FlatBridgeHeap := { importLevel4Fn := impUncomp, overflowOf := fun id => if id == arId then 1 else 0 }
    let st0 := initFBState [(0, .ext (.hashLifeState off (.level4 nw ne sw se))), (1, .ext (.arena arId))] hp
    let locs85 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
      2 (.ext (.level4 nw ne sw se)))
      3 (.ext (.pairVal (.boxedInt 0) (.pairVal (.boxedInt 0) (.boxedUInt 4294967295)))))
      4 (.i32 0))
      5 (.ext (.pairVal (.boxedInt 0) (.boxedUInt 4294967295))))
      6 (.i32 0))
      7 (.i32 4294967295)
    have hpre (k : Nat) :
        Jvm.runJvmRes fbHooks (k + 58) FlatHashLifeCellStateKt_internMacroCellDag_prog st0 =
        Jvm.runJvmRes fbHooks k FlatHashLifeCellStateKt_internMacroCellDag_prog
          { pc := 85, stack := [.i32 (if (arId == arId) = true then 1 else 0)],
            locals := locs85, jvmHeap := {}, heap := hp } := rfl
    rw [fb_runJvm_eq_runJvmRes]
    change (Jvm.runJvmRes fbHooks (122 + 58) FlatHashLifeCellStateKt_internMacroCellDag_prog st0).map Prod.fst = _
    rw [hpre 122, beq_self_eq_true]
    rfl
  · rw [fb_runJvm_eq_runJvmRes]
    rfl

theorem flat_internMacroCellDag_nonLevel4_ok_overflow_throws_equiv (arId mcId nw ne sw se : Nat) (off : UInt64)
    (internFn : Nat → Nat → FlatBridgeExt → UInt32)
    (hvalid : internFn 0 arId (.cellNode mcId nw ne sw se) ≠ 4294967295) :
    let node := FlatBridgeExt.cellNode mcId nw ne sw se
    Jvm.runJvm fbHooks 60 FlatHashLifeCellStateKt_internMacroCellDag_prog
      (initFBState [(0, .ext (.hashLifeState off node)), (1, .ext (.arena arId))]
        { internFn := internFn }) =
      some (.ext (.pairVal (.boxedOffset off) (.boxedUInt (internFn 0 arId node)))) ∧
    Jvm.runJvm fbHooks 60 FlatHashLifeCellStateKt_internMacroCellDag_prog
      (initFBState [(0, .ext (.hashLifeState off node)), (1, .ext (.arena arId))]
        { internFn := fun _ _ _ => 4294967295, overflowOf := fun id => if id == arId then 1 else 0 }) =
      some .null ∧
    Jvm.runJvm fbHooks 60 FlatHashLifeCellStateKt_internMacroCellDag_prog
      (initFBState [(0, .ext (.hashLifeState off node)), (1, .ext (.arena arId))]
        { internFn := fun _ _ _ => 4294967295, overflowOf := fun _ => 0 }) =
      none := by
  dsimp only
  let node := FlatBridgeExt.cellNode mcId nw ne sw se
  refine ⟨?_, ?_, ?_⟩
  · have hne : (internFn 0 arId node == 4294967295) = false := beq_false_of_ne hvalid
    let hp : FlatBridgeHeap := { internFn := internFn }
    let st0 := initFBState [(0, .ext (.hashLifeState off node)), (1, .ext (.arena arId))] hp
    let jh1 : Jvm.JvmHeap FlatBridgeExt := { objects := #[.instance "java/util/LinkedHashMap" []] }
    let locs107 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
      2 (.ext node)) 3 (.heapRef 0)) 4 (.i32 (internFn 0 arId node))
    let st107 : FBState := {
      pc := 107, stack := [.i32 4294967295, .i32 (internFn 0 arId node)],
      locals := locs107, jvmHeap := jh1, heap := hp
    }
    have hpre (k : Nat) :
        Jvm.runJvmRes fbHooks (k + 25) FlatHashLifeCellStateKt_internMacroCellDag_prog st0 =
        Jvm.runJvmRes fbHooks k FlatHashLifeCellStateKt_internMacroCellDag_prog st107 := rfl
    have hbr :
        Jvm.runJvmRes fbHooks 35 FlatHashLifeCellStateKt_internMacroCellDag_prog st107 =
        Jvm.runJvmRes fbHooks 34 FlatHashLifeCellStateKt_internMacroCellDag_prog
          { st107 with pc := 108, stack := [] } :=
      runJvmRes_if_icmpeq_ne fbHooks 34 115 FlatHashLifeCellStateKt_internMacroCellDag_prog st107
        (internFn 0 arId node) 4294967295 [] rfl rfl hne
    rw [fb_runJvm_eq_runJvmRes]
    change (Jvm.runJvmRes fbHooks (35 + 25) FlatHashLifeCellStateKt_internMacroCellDag_prog st0).map Prod.fst = _
    rw [hpre 35, hbr]
    rfl
  · let hp : FlatBridgeHeap :=
      { internFn := fun _ _ _ => 4294967295, overflowOf := fun id => if id == arId then 1 else 0 }
    let st0 := initFBState [(0, .ext (.hashLifeState off node)), (1, .ext (.arena arId))] hp
    let jh1 : Jvm.JvmHeap FlatBridgeExt := { objects := #[.instance "java/util/LinkedHashMap" []] }
    let locs117 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
      2 (.ext node)) 3 (.heapRef 0)) 4 (.i32 4294967295)
    have hpre (k : Nat) :
        Jvm.runJvmRes fbHooks (k + 28) FlatHashLifeCellStateKt_internMacroCellDag_prog st0 =
        Jvm.runJvmRes fbHooks k FlatHashLifeCellStateKt_internMacroCellDag_prog
          { pc := 117, stack := [.i32 (if (arId == arId) = true then 1 else 0)],
            locals := locs117, jvmHeap := jh1, heap := hp } := rfl
    rw [fb_runJvm_eq_runJvmRes]
    change (Jvm.runJvmRes fbHooks (32 + 28) FlatHashLifeCellStateKt_internMacroCellDag_prog st0).map Prod.fst = _
    rw [hpre 32, beq_self_eq_true]
    rfl
  · rfl

theorem flat_internMacroCellDag_overflow_null_equiv :
    Jvm.runJvm fbHooks 40 FlatHashLifeCellStateKt_internMacroCellDag_prog
      (initFBState [(0, .ext (.hashLifeState 0 (.macroCell 0))), (1, .ext (.arena 0))]
        { internFn := fun _ _ _ => 4294967295, overflowOf := fun id => if id == 0 then 1 else 0 }) =
    some .null := rfl

theorem flat_internMacroCellDag_intern_memoHit_equiv (arId mcId : Nat) (cached : UInt32) :
    let (mapAddr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance "java/util/LinkedHashMap" [])
    Jvm.runJvm fbHooks 40 FlatHashLifeCellStateKt_internMacroCellDag_intern_prog
      (initFBState [(0, .heapRef mapAddr), (1, .ext (.arena arId)), (2, .ext (.macroCell mcId))]
        { memoMaps := [(mapAddr, [(.macroCell mcId, cached)])] } jh) = some (.i32 cached) := by
  dsimp only
  let jh0 : Jvm.JvmHeap FlatBridgeExt := { objects := #[.instance "java/util/LinkedHashMap" []] }
  let jh1 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[.instance "java/util/LinkedHashMap" [], .instance idKeyCls [("node", .ext (.macroCell mcId))]] }
  let hp : FlatBridgeHeap := { memoMaps := [(0, [(.macroCell mcId, cached)])] }
  let st0 := initFBState [(0, .heapRef 0), (1, .ext (.arena arId)), (2, .ext (.macroCell mcId))] hp jh0
  let locs8 := Jvm.setLocal st0.locals 3 (.heapRef 1)
  have hpre7 (k : Nat) :
      Jvm.runJvmRes fbHooks (k + 7) FlatHashLifeCellStateKt_internMacroCellDag_intern_prog st0 =
      Jvm.runJvmRes fbHooks k FlatHashLifeCellStateKt_internMacroCellDag_intern_prog
        { pc := 7, stack := [.heapRef 1, .heapRef 0], locals := locs8, jvmHeap := jh1, heap := hp } := rfl
  have hm : fbMemoGetChecked? hp 0 (.macroCell mcId) = some (some cached) := by
    simp [fbMemoGetChecked?, fbMemoFind?, fbBeqRefExt, hp]
  have hstep7 :
      Jvm.stepInstr fbHooks
        (.invokeinterface "java/util/Map" "get" "(Ljava/lang/Object;)Ljava/lang/Object;")
        { pc := 7, stack := [.heapRef 1, .heapRef 0], locals := locs8, jvmHeap := jh1, heap := hp } =
      Sum.inl (some { pc := 8, stack := [.ext (.boxedUInt cached)], locals := locs8, jvmHeap := jh1, heap := hp }) := by
    have hgen :
        Jvm.stepInstr fbHooks
          (.invokeinterface "java/util/Map" "get" "(Ljava/lang/Object;)Ljava/lang/Object;")
          { pc := 7, stack := [.heapRef 1, .heapRef 0], locals := locs8, jvmHeap := jh1, heap := hp } =
        fbHooks.stepInvokeInterface
          { pc := 7, stack := [.heapRef 1, .heapRef 0], locals := locs8, jvmHeap := jh1, heap := hp }
          "java/util/Map" "get" "(Ljava/lang/Object;)Ljava/lang/Object;" := rfl
    rw [hgen]
    exact mkSimpleHooks_stepInvokeInterface_two
      { pc := 7, stack := [.heapRef 1, .heapRef 0], locals := locs8, jvmHeap := jh1, heap := hp }
      "java/util/Map" "get" "(Ljava/lang/Object;)Ljava/lang/Object;"
      (.heapRef 0) (.heapRef 1) (.ext (.boxedUInt cached)) jh1 hp rfl rfl (by
        dsimp only
        change (match fbMemoGetChecked? hp 0 (.macroCell mcId) with
          | some (some id) => some (some (Jvm.JvmVal.ext (FlatBridgeExt.boxedUInt id)), jh1, hp)
          | some none => some (some Jvm.JvmVal.null, jh1, hp)
          | none => none) = _
        rw [hm])
  rw [fb_runJvm_eq_runJvmRes]
  change (Jvm.runJvmRes fbHooks (33 + 7) FlatHashLifeCellStateKt_internMacroCellDag_intern_prog st0).map Prod.fst = _
  rw [hpre7 33,
    fb_runRes_nonbranch (instr := .invokeinterface "java/util/Map" "get" "(Ljava/lang/Object;)Ljava/lang/Object;")
      rfl rfl hstep7]
  rfl

theorem flat_internMacroCellDag_intern_miss_leaf_equiv (arId mcId : Nat)
    (nodeFn : Nat → FlatBridgeExt → UInt32 → UInt32 → UInt32 → UInt32 → UInt32) :
    let (mapAddr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance "java/util/LinkedHashMap" [])
    let res := nodeFn arId (.macroCell mcId) 4294967295 4294967295 4294967295 4294967295
    ∃ endSt,
      Jvm.runJvmRes fbHooks 60 FlatHashLifeCellStateKt_internMacroCellDag_intern_prog
        (initFBState [(0, .heapRef mapAddr), (1, .ext (.arena arId)), (2, .ext (.macroCell mcId))]
          { memoMaps := [], importNodeFn := nodeFn } jh) =
        some (.i32 res, endSt) ∧
      fbMemoGet endSt.heap mapAddr (.macroCell mcId) = some res := by
  dsimp only
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 fbHooks 60 _ _ _ rfl rfl, ?_⟩
  simp [fbMemoGet, fbMemoFind?, fbBeqRefExt]; rfl

theorem flat_internMacroCellDag_intern_cellNode_equiv (arId mcId nw ne sw se : Nat)
    (recFn : Nat → Nat → FlatBridgeExt → UInt32)
    (nodeFn : Nat → FlatBridgeExt → UInt32 → UInt32 → UInt32 → UInt32 → UInt32) :
    let (mapAddr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance "java/util/LinkedHashMap" [])
    let node := FlatBridgeExt.cellNode mcId nw ne sw se
    let nwId := recFn mapAddr arId (.macroCell nw)
    let neId := recFn mapAddr arId (.macroCell ne)
    let swId := recFn mapAddr arId (.macroCell sw)
    let seId := recFn mapAddr arId (.macroCell se)
    let res := nodeFn arId node nwId neId swId seId
    ∃ endSt,
      Jvm.runJvmRes fbHooks 90 FlatHashLifeCellStateKt_internMacroCellDag_intern_prog
        (initFBState [(0, .heapRef mapAddr), (1, .ext (.arena arId)), (2, .ext node)]
          { memoMaps := [], internFn := recFn, importNodeFn := nodeFn } jh) =
        some (.i32 res, endSt) ∧
      fbMemoGet endSt.heap mapAddr node = some res := by
  dsimp only
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 fbHooks 90 _ _ _ rfl rfl, ?_⟩
  simp [fbMemoGet, fbMemoFind?, fbBeqRefExt]; rfl

theorem flat_state_init_equiv (off : UInt64) (rid : UInt32) (arId : Nat)
    (cellPop : Array UInt64) (hrid_nonneg : !rid.toBitVec.slt 0#32) (hrid_lt : rid.toNat < cellPop.size) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance flatStateCls [])
    ∃ endSt,
      Jvm.runJvmRes fbHooks 35 FlatHashLifeCellState_init_prog
        (initFBState [(0, .heapRef addr), (1, .i64 off), (3, .i32 rid), (4, .ext (.arena arId))]
          { cellPop := cellPop } jh) =
        some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap addr "population" = some (.i64 cellPop[rid.toNat]) := by
  dsimp only
  let hp : FlatBridgeHeap := { cellPop := cellPop }
  let jh0 : Jvm.JvmHeap FlatBridgeExt := { objects := #[.instance flatStateCls []] }
  let st0 := initFBState [(0, .heapRef 0), (1, .i64 off), (3, .i32 rid), (4, .ext (.arena arId))] hp jh0
  let jhMid : Jvm.JvmHeap FlatBridgeExt := {
    objects := #[.instance flatStateCls
      [("arena", .ext (.arena arId)), ("rootNodeId", .i32 rid), ("offset", .i64 off)]]
  }
  let stAtGet : FBState := {
    pc := 20
    stack := [.i32 rid, .ext (.cellPopArr cellPop), .heapRef 0]
    locals := st0.locals
    jvmHeap := jhMid
    heap := hp
  }
  let stAfterGet : FBState := {
    pc := 21
    stack := [.i64 cellPop[rid.toNat], .heapRef 0]
    locals := st0.locals
    jvmHeap := jhMid
    heap := hp
  }
  have hpre : Jvm.runJvmRes fbHooks 35 FlatHashLifeCellState_init_prog st0 =
      Jvm.runJvmRes fbHooks 15 FlatHashLifeCellState_init_prog stAtGet := rfl
  have hget : Jvm.runJvmRes fbHooks 15 FlatHashLifeCellState_init_prog stAtGet =
      Jvm.runJvmRes fbHooks 14 FlatHashLifeCellState_init_prog stAfterGet := by
    apply runJvmRes_invokestatic _ _ _ _ _ "kotlin/ULongArray" "get-s-VKNKU" "([JI)J" rfl
    have harg : (List.take (countDescArgs "([JI)J") stAtGet.stack).reverse =
        [Jvm.JvmVal.ext (.cellPopArr cellPop), Jvm.JvmVal.i32 rid] := rfl
    have hdrop : List.drop (countDescArgs "([JI)J") stAtGet.stack = [Jvm.JvmVal.heapRef 0] := rfl
    conv => lhs; whnf
    rw [harg, hdrop, fbInvokeStatic_getCellPop, fbULongArrayGet_of_lt cellPop rid hrid_nonneg hrid_lt]
    rfl
  change ∃ endSt, Jvm.runJvmRes fbHooks 35 FlatHashLifeCellState_init_prog st0 = some (.unit, endSt) ∧
    fbGetField? endSt.jvmHeap 0 "population" = some (.i64 cellPop[rid.toNat])
  rw [hpre, hget]
  exact ⟨_, rfl, rfl⟩

theorem flat_state_init_oob_throws (off : UInt64) (arId : Nat) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance flatStateCls [])
    Jvm.runJvm fbHooks 35 FlatHashLifeCellState_init_prog
      (initFBState [(0, .heapRef addr), (1, .i64 off), (3, .i32 2), (4, .ext (.arena arId))]
        { cellPop := #[10, 20] } jh) = none := rfl

theorem flat_state_init_neg_throws (off : UInt64) (arId : Nat) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance flatStateCls [])
    Jvm.runJvm fbHooks 35 FlatHashLifeCellState_init_prog
      (initFBState [(0, .heapRef addr), (1, .i64 off), (3, .i32 4294967295), (4, .ext (.arena arId))]
        { cellPop := #[10, 20] } jh) = none := rfl

theorem flat_state_init1_and_clinit_equiv (off : UInt64) (rid : UInt32) (arId : Nat)
    (cellPop : Array UInt64) (hrid_nonneg : !rid.toBitVec.slt 0#32) (hrid_lt : rid.toNat < cellPop.size) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance flatStateCls [])
    (∃ endSt,
      Jvm.runJvmRes fbHooks 20 FlatHashLifeCellState_init_1_prog
        (initFBState [(0, .heapRef addr), (1, .i64 off), (3, .i32 rid), (4, .ext (.arena arId))]
          { cellPop := cellPop } jh) =
        some (.unit, endSt)) ∧
    Jvm.runJvm fbHooks 5 FlatHashLifeCellState_clinit_prog (initFBState []) = some .unit := by
  refine ⟨?_, rfl⟩
  dsimp only
  let hp : FlatBridgeHeap := { cellPop := cellPop }
  let jh0 : Jvm.JvmHeap FlatBridgeExt := { objects := #[.instance flatStateCls []] }
  let st0 := initFBState [(0, .heapRef 0), (1, .i64 off), (3, .i32 rid), (4, .ext (.arena arId))] hp jh0
  let jh1 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[.instance flatStateCls
        [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena arId)),
         ("population", .i64 cellPop[rid.toNat])]] }
  let st4 : FBState :=
    { pc := 4, stack := [.ext (.arena arId), .i32 rid, .i64 off, .heapRef 0],
      locals := st0.locals, jvmHeap := jh0, heap := hp }
  have hpre : Jvm.runJvmRes fbHooks 20 FlatHashLifeCellState_init_1_prog st0 =
      Jvm.runJvmRes fbHooks 16 FlatHashLifeCellState_init_1_prog st4 := rfl
  have hstep4 :
      Jvm.stepInstr fbHooks
        (.invokespecial flatStateCls "<init>" "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)V") st4 =
      Sum.inl (some { st4 with pc := 5, stack := [], jvmHeap := jh1 }) := by
    have hgen :
        Jvm.stepInstr fbHooks
          (.invokespecial flatStateCls "<init>" "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)V") st4 =
        fbHooks.stepInvokeSpecial st4 flatStateCls "<init>"
          "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)V" := rfl
    rw [hgen]
    exact mkSimpleHooks_stepInvokeSpecial_void st4 flatStateCls "<init>"
      "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)V"
      [.heapRef 0, .i64 off, .i32 rid, .ext (.arena arId)] [] jh1 hp rfl (by
        dsimp only
        change (match fbULongArrayGet cellPop rid with
          | some pop =>
            let jh' := jh0.set 0 (.instance flatStateCls
              [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena arId)), ("population", .i64 pop)])
            some (none, jh', hp)
          | none => none) = _
        rw [fbULongArrayGet_of_lt cellPop rid hrid_nonneg hrid_lt]
        rfl)
  change ∃ endSt, Jvm.runJvmRes fbHooks 20 FlatHashLifeCellState_init_1_prog st0 = some (.unit, endSt)
  rw [hpre, fb_runRes_nonbranch (instr := .invokespecial flatStateCls "<init>"
      "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)V") rfl rfl hstep4]
  exact ⟨_, rfl⟩

theorem flat_state_getters_equiv (off : UInt64) (rid : UInt32) (arId : Nat) :
    let (a2, jh2) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena arId)), ("aliveCells", .ext (.offsetSet [] none)), ("population", .i64 42)])
    Jvm.runJvm fbHooks 10 FlatHashLifeCellState_getOffset_prog (initFBState [(0, .heapRef a2)] {} jh2) =
      some (.i64 off) ∧
    Jvm.runJvm fbHooks 10 FlatHashLifeCellState_getRootNodeId_prog (initFBState [(0, .heapRef a2)] {} jh2) =
      some (.i32 rid) ∧
    Jvm.runJvm fbHooks 10 FlatHashLifeCellState_getArena_prog (initFBState [(0, .heapRef a2)] {} jh2) =
      some (.ext (.arena arId)) ∧
    Jvm.runJvm fbHooks 10 FlatHashLifeCellState_getAliveCells_prog (initFBState [(0, .heapRef a2)] {} jh2) =
      some (.ext (.offsetSet [] none)) ∧
    Jvm.runJvm fbHooks 10 FlatHashLifeCellState_access_getPopulation_p_prog (initFBState [(0, .heapRef a2)] {} jh2) =
      some (.i64 42) ∧
    Jvm.runJvm fbHooks 15 FlatHashLifeCellState_toString_prog (initFBState [(0, .heapRef a2)] {} jh2) =
      some (.str "FlatHashLifeCellState([])") :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem flat_state_toString_equiv (off : UInt64) (rid : UInt32) (arId : Nat) (cells : List UInt64) :
    let (a2, jh2) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena arId)), ("aliveCells", .ext (.offsetSet cells none))])
    Jvm.runJvm fbHooks 15 FlatHashLifeCellState_toString_prog (initFBState [(0, .heapRef a2)] {} jh2) =
      some (.str ("FlatHashLifeCellState(" ++ formatOffsetSet cells ++ ")")) := rfl

theorem flat_state_fitsInIntRange_equiv (arId : Nat) (off : UInt64) (rid : UInt32)
    (rfFn : Nat → UInt32 → UInt32 → UInt32 → Bool)
    (curFn : Nat → UInt32 → UInt32 → UInt32 → Bool × Nat)
    (pxFn pyFn : Nat → Bool → Nat → Bool) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena arId))])
    let ox := unpackIntOffsetX off
    let oy := unpackIntOffsetY off
    let rf := rfFn arId rid ox oy
    let cur := curFn arId rid ox oy
    let px := pxFn arId cur.1 cur.2
    let py := pyFn arId cur.1 cur.2
    Jvm.runJvm fbHooks 60 FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog
      (initFBState [(0, .heapRef addr)]
        { rootFitsFn := rfFn, cellCursorStartFn := curFn, emitsPastXFn := pxFn, emitsPastYFn := pyFn } jh) =
    some (.i32 (if fitsInIntRangeModel rf px py then 1 else 0)) := by
  dsimp only
  let jh : Jvm.JvmHeap FlatBridgeExt := { objects := #[.instance flatStateCls
    [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena arId))]] }
  let hp : FlatBridgeHeap :=
    { rootFitsFn := rfFn, cellCursorStartFn := curFn, emitsPastXFn := pxFn, emitsPastYFn := pyFn }
  let st0 := initFBState [(0, .heapRef 0)] hp jh
  let cur := curFn arId rid (unpackIntOffsetX off) (unpackIntOffsetY off)
  let locs1 := Jvm.setLocal st0.locals 1 (.ext (.cursorStack cur.1 cur.2))
  have h11 (k : Nat) :
      Jvm.runJvmRes fbHooks (k + 11) FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog st0 =
      Jvm.runJvmRes fbHooks k FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog
        { pc := 11, stack := [.i32 (if rfFn arId rid (unpackIntOffsetX off) (unpackIntOffsetY off) then 1 else 0)],
          locals := st0.locals, jvmHeap := jh, heap := hp } := rfl
  rw [fb_runJvm_eq_runJvmRes]
  change (Jvm.runJvmRes fbHooks (49 + 11) FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog st0).map Prod.fst = _
  rw [h11 49]
  cases hrf : rfFn arId rid (unpackIntOffsetX off) (unpackIntOffsetY off)
  · have h30 (k : Nat) :
        Jvm.runJvmRes fbHooks (k + 17) FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog
          { pc := 11, stack := [.i32 (if false then 1 else 0)], locals := st0.locals, jvmHeap := jh, heap := hp } =
        Jvm.runJvmRes fbHooks k FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog
          { pc := 30, stack := [.i32 (if pxFn arId cur.1 cur.2 then 1 else 0)],
            locals := locs1, jvmHeap := jh, heap := hp } := rfl
    rw [show (49 : Nat) = 32 + 17 from rfl, h30 32]
    cases hpx : pxFn arId cur.1 cur.2
    · have h35 (k : Nat) :
          Jvm.runJvmRes fbHooks (k + 5) FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog
            { pc := 30, stack := [.i32 (if false then 1 else 0)], locals := locs1, jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes fbHooks k FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog
            { pc := 35, stack := [.i32 (if pyFn arId cur.1 cur.2 then 1 else 0)],
              locals := locs1, jvmHeap := jh, heap := hp } := rfl
      rw [show (32 : Nat) = 27 + 5 from rfl, h35 27]
      cases hpy : pyFn arId cur.1 cur.2 <;> rfl
    · rfl
  · rfl

theorem flat_state_containsOffset_and_access_equiv (arId : Nat) (off elem : UInt64) (rid : UInt32)
    (ccFn : Nat → UInt32 → UInt64 → UInt64 → Bool)
    (coFn : Nat → UInt64 → Bool) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena arId))])
    let relX := UInt64.ofBitVec ((unpackIntOffsetX elem).toBitVec.signExtend 64) -
      UInt64.ofBitVec ((unpackIntOffsetX off).toBitVec.signExtend 64)
    let relY := UInt64.ofBitVec ((unpackIntOffsetY elem).toBitVec.signExtend 64) -
      UInt64.ofBitVec ((unpackIntOffsetY off).toBitVec.signExtend 64)
    Jvm.runJvm fbHooks 35 FlatHashLifeCellState_containsOffset_prog
      (initFBState [(0, .heapRef addr), (1, .i64 elem)] { containsCellFn := ccFn } jh) =
      some (.i32 (if ccFn arId rid relX relY then 1 else 0)) ∧
    Jvm.runJvm fbHooks 15 FlatHashLifeCellState_access_containsOffset_prog
      (initFBState [(0, .heapRef addr), (1, .i64 elem)] { containsOffsetFn := coFn } jh) =
      some (.i32 (if coFn addr elem then 1 else 0)) :=
  ⟨rfl, rfl⟩

theorem flat_state_offsetBy_fits_equiv (off delta : UInt64) (rid : UInt32)
    (cellPop : Array UInt64) (hrid_nonneg : !rid.toBitVec.slt 0#32) (hrid_lt : rid.toNat < cellPop.size) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))])
    ∃ newAddr endSt,
      Jvm.runJvmRes fbHooks 40 FlatHashLifeCellState_offsetBy_prog
        (initFBState [(0, .heapRef addr), (1, .i64 delta)]
          { cellPop := cellPop, rootFitsFn := fun _ _ _ _ => true } jh) =
        some (.heapRef newAddr, endSt) ∧
      fbGetField? endSt.jvmHeap newAddr "offset" = some (.i64 (addIntOffset off delta)) := by
  dsimp only
  let hp : FlatBridgeHeap := { cellPop := cellPop, rootFitsFn := fun _ _ _ _ => true }
  let jh0 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))]] }
  let st0 := initFBState [(0, .heapRef 0), (1, .i64 delta)] hp jh0
  let jhPre : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[
        .instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))],
        .instance flatStateCls []
      ] }
  let jhPost : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[
        .instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))],
        .instance flatStateCls [("offset", .i64 (addIntOffset off delta)), ("rootNodeId", .i32 rid),
          ("arena", .ext (.arena 0)), ("population", .i64 cellPop[rid.toNat])]
      ] }
  let st11 : FBState :=
    { pc := 11,
      stack := [.null, .ext (.arena 0), .i32 rid, .i64 (addIntOffset off delta), .heapRef 1, .heapRef 1],
      locals := st0.locals, jvmHeap := jhPre, heap := hp }
  have hpre : Jvm.runJvmRes fbHooks 40 FlatHashLifeCellState_offsetBy_prog st0 =
      Jvm.runJvmRes fbHooks 29 FlatHashLifeCellState_offsetBy_prog st11 := rfl
  let ctorDesc := "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V"
  have hstep11 :
      Jvm.stepInstr fbHooks (.invokespecial flatStateCls "<init>" ctorDesc) st11 =
      Sum.inl (some { st11 with pc := 12, stack := [.heapRef 1], jvmHeap := jhPost }) := by
    have hgen :
        Jvm.stepInstr fbHooks (.invokespecial flatStateCls "<init>" ctorDesc) st11 =
        fbHooks.stepInvokeSpecial st11 flatStateCls "<init>" ctorDesc := rfl
    rw [hgen]
    exact mkSimpleHooks_stepInvokeSpecial_void st11 flatStateCls "<init>" ctorDesc
      [.heapRef 1, .i64 (addIntOffset off delta), .i32 rid, .ext (.arena 0), .null] [.heapRef 1] jhPost hp rfl (by
        dsimp only
        change (match fbULongArrayGet cellPop rid with
          | some pop =>
            let jh' := jhPre.set 1 (.instance flatStateCls
              [("offset", .i64 (addIntOffset off delta)), ("rootNodeId", .i32 rid),
               ("arena", .ext (.arena 0)), ("population", .i64 pop)])
            some (none, jh', hp)
          | none => none) = _
        rw [fbULongArrayGet_of_lt cellPop rid hrid_nonneg hrid_lt]
        rfl)
  change ∃ newAddr endSt, Jvm.runJvmRes fbHooks 40 FlatHashLifeCellState_offsetBy_prog st0 =
      some (.heapRef newAddr, endSt) ∧ fbGetField? endSt.jvmHeap newAddr "offset" = some (.i64 (addIntOffset off delta))
  rw [hpre, fb_runRes_nonbranch (instr := .invokespecial flatStateCls "<init>" ctorDesc) rfl rfl hstep11]
  exact ⟨1, _, rfl, rfl⟩

def fbOffsetFallbackAcc (delta : UInt64) (acc : List UInt64) : List UInt64 → List UInt64
  | [] => acc
  | c :: rest =>
    let shifted := addIntOffset c delta
    let acc' := if !acc.contains shifted then acc ++ [shifted] else acc
    fbOffsetFallbackAcc delta acc' rest

theorem flat_state_offsetBy_fallback_list_equiv_extra
    (off delta : UInt64) (rid : UInt32) (cells : List UInt64)
    (rf px py : Bool) (hfail : fitsInIntRangeModel rf px py = false)
    (cellPop : Array UInt64) (hrid_nonneg : !rid.toBitVec.slt 0#32) (hrid_lt : rid.toNat < cellPop.size)
    (extra : Nat) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet cells none))])
    Jvm.runJvm fbHooks (23 * cells.length + 40 + extra) FlatHashLifeCellState_offsetBy_prog
      (initFBState [(0, .heapRef addr), (1, .i64 delta)]
        { cellPop := cellPop, rootFitsFn := fun _ _ _ _ => rf,
          emitsPastXFn := fun _ _ _ => px, emitsPastYFn := fun _ _ _ => py } jh) =
    some (.ext (.cellState (fbOffsetFallbackAcc delta [] cells) none)) := by
  dsimp only
  let hp0 : FlatBridgeHeap :=
    { cellPop := cellPop, rootFitsFn := fun _ _ _ _ => rf,
      emitsPastXFn := fun _ _ _ => px, emitsPastYFn := fun _ _ _ => py }
  let jh0 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet cells none))]] }
  let st0 := initFBState [(0, .heapRef 0), (1, .i64 delta)] hp0 jh0
  let jhPre : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[
        .instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
          ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet cells none))],
        .instance flatStateCls []
      ] }
  let jhPost : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[
        .instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
          ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet cells none))],
        .instance flatStateCls [("offset", .i64 (addIntOffset off delta)), ("rootNodeId", .i32 rid),
          ("arena", .ext (.arena 0)), ("population", .i64 cellPop[rid.toNat])]
      ] }
  let jhLoop : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[
        .instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
          ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet cells none))],
        .instance flatStateCls [("offset", .i64 (addIntOffset off delta)), ("rootNodeId", .i32 rid),
          ("arena", .ext (.arena 0)), ("population", .i64 cellPop[rid.toNat])],
        .instance "java/util/HashSet" [("setId", .i32 0)]
      ] }
  let locsLoop := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
    3 (.heapRef 1)) 4 (.ext (.offsetSet cells none))) 5 (.heapRef 2)) 6 (.i32 0)) 7 (.ext (.iterRef 0))
  let ctorDesc := "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V"
  let st11 : FBState :=
    { pc := 11,
      stack := [.null, .ext (.arena 0), .i32 rid, .i64 (addIntOffset off delta), .heapRef 1, .heapRef 1],
      locals := st0.locals, jvmHeap := jhPre, heap := hp0 }
  have hstep11 :
      Jvm.stepInstr fbHooks (.invokespecial flatStateCls "<init>" ctorDesc) st11 =
      Sum.inl (some { st11 with pc := 12, stack := [.heapRef 1], jvmHeap := jhPost }) := by
    have hgen :
        Jvm.stepInstr fbHooks (.invokespecial flatStateCls "<init>" ctorDesc) st11 =
        fbHooks.stepInvokeSpecial st11 flatStateCls "<init>" ctorDesc := rfl
    rw [hgen]
    exact mkSimpleHooks_stepInvokeSpecial_void st11 flatStateCls "<init>" ctorDesc
      [.heapRef 1, .i64 (addIntOffset off delta), .i32 rid, .ext (.arena 0), .null] [.heapRef 1] jhPost hp0 rfl (by
        dsimp only
        change (match fbULongArrayGet cellPop rid with
          | some pop =>
            let jh' := jhPre.set 1 (.instance flatStateCls
              [("offset", .i64 (addIntOffset off delta)), ("rootNodeId", .i32 rid),
               ("arena", .ext (.arena 0)), ("population", .i64 pop)])
            some (none, jh', hp0)
          | none => none) = _
        rw [fbULongArrayGet_of_lt cellPop rid hrid_nonneg hrid_lt]
        rfl)
  have hpre : ∀ f,
      Jvm.runJvmRes fbHooks (f + 30) FlatHashLifeCellState_offsetBy_prog st0 =
      Jvm.runJvmRes fbHooks f FlatHashLifeCellState_offsetBy_prog
        ⟨33, [], locsLoop, jhLoop,
          { hp0 with
            hashSets := [(0, [])], nextHashSetId := 1,
            iters := [(0, cells.map (fun p => .ext (.boxedOffset p)))], nextIterId := 1 }⟩ := by
    intro f
    have h0_11 :
        Jvm.runJvmRes fbHooks (f + 30) FlatHashLifeCellState_offsetBy_prog st0 =
        Jvm.runJvmRes fbHooks (f + 19) FlatHashLifeCellState_offsetBy_prog st11 := rfl
    have h12_15 :
        Jvm.runJvmRes fbHooks (f + 18) FlatHashLifeCellState_offsetBy_prog
          { st11 with pc := 12, stack := [.heapRef 1], jvmHeap := jhPost } =
        Jvm.runJvmRes fbHooks (f + 15) FlatHashLifeCellState_offsetBy_prog
          ⟨15, [.i32 (if fitsInIntRangeModel rf px py then 1 else 0)],
            Jvm.setLocal st0.locals 3 (.heapRef 1), jhPost, hp0⟩ := rfl
    rw [h0_11, fb_runRes_nonbranch (instr := .invokespecial flatStateCls "<init>" ctorDesc) rfl rfl hstep11,
        h12_15, hfail]
    rfl
  have hloop : ∀ (rem acc : List UInt64) (ls : Nat → FBVal) (f : Nat),
      ls 1 = .i64 delta → ls 5 = .heapRef 2 → ls 7 = .ext (.iterRef 0) →
      ∃ endSt,
        Jvm.runJvmRes fbHooks (23 * rem.length + 7 + f) FlatHashLifeCellState_offsetBy_prog
          ⟨33, [], ls, jhLoop,
            { hp0 with
              hashSets := [(0, acc)], nextHashSetId := 1,
              iters := [(0, rem.map (fun p => .ext (.boxedOffset p)))], nextIterId := 1 }⟩ =
        some (.ext (.cellState (fbOffsetFallbackAcc delta acc rem) none), endSt) := by
    intro rem
    induction rem with
    | nil =>
      intro acc ls f _ h5 h7
      rw [show 23 * ([] : List UInt64).length + 7 + f = (f + 6) + 1 by simp; omega]
      rw [fb_runRes_nonbranch (by rfl) rfl (fb_step_aload h7)]
      have h34_56 :
          Jvm.runJvmRes fbHooks (f + 6) FlatHashLifeCellState_offsetBy_prog
            ⟨34, [.ext (.iterRef 0)], ls, jhLoop,
              { hp0 with hashSets := [(0, acc)], nextHashSetId := 1, iters := [(0, [])], nextIterId := 1 }⟩ =
          Jvm.runJvmRes fbHooks (f + 4) FlatHashLifeCellState_offsetBy_prog
            ⟨56, [], ls, jhLoop,
              { hp0 with hashSets := [(0, acc)], nextHashSetId := 1, iters := [(0, [])], nextIterId := 1 }⟩ := rfl
      have h56 :
          ∃ endSt,
            Jvm.runJvmRes fbHooks (f + 4) FlatHashLifeCellState_offsetBy_prog
              ⟨56, [], ls, jhLoop,
                { hp0 with hashSets := [(0, acc)], nextHashSetId := 1, iters := [(0, [])], nextIterId := 1 }⟩ =
            some (.ext (.cellState (fbOffsetFallbackAcc delta acc []) none), endSt) := by
        rw [show f + 4 = (f + 3) + 1 by omega]
        rw [fb_runRes_nonbranch (by rfl) rfl (fb_step_aload h5)]
        exact ⟨_, rfl⟩
      obtain ⟨endSt, hend⟩ := h56
      exact ⟨endSt, h34_56.trans hend⟩
    | cons c rest ih =>
      intro acc ls f h1 h5 h7
      let shifted := addIntOffset c delta
      let acc' := if !acc.contains shifted then acc ++ [shifted] else acc
      let hpA : FlatBridgeHeap :=
        { hp0 with
          hashSets := [(0, acc)], nextHashSetId := 1,
          iters := [(0, (c :: rest).map (fun p => .ext (.boxedOffset p)))], nextIterId := 1 }
      let hpB : FlatBridgeHeap :=
        { hp0 with
          hashSets := [(0, acc)], nextHashSetId := 1,
          iters := [(0, rest.map (fun p => .ext (.boxedOffset p)))], nextIterId := 1 }
      let hpC : FlatBridgeHeap :=
        { hp0 with
          hashSets := [(0, acc')], nextHashSetId := 1,
          iters := [(0, rest.map (fun p => .ext (.boxedOffset p)))], nextIterId := 1 }
      let ls1 := Jvm.setLocal ls 8 (.ext (.boxedOffset c))
      let ls2 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal ls1 9 (.i64 c)) 12 (.heapRef 2)) 11 (.i32 0)
      have hstep :
          Jvm.runJvmRes fbHooks (23 * (c :: rest).length + 7 + f) FlatHashLifeCellState_offsetBy_prog
            ⟨33, [], ls, jhLoop, hpA⟩ =
          Jvm.runJvmRes fbHooks (23 * rest.length + 7 + f) FlatHashLifeCellState_offsetBy_prog
            ⟨33, [], ls2, jhLoop, hpC⟩ := by
        rw [show 23 * (c :: rest).length + 7 + f = (23 * rest.length + 7 + f) + 23 by simp; omega]
        rw [fb_runRes_nonbranch (by rfl) rfl (fb_step_aload h7)]
        have h34_36 :
            Jvm.runJvmRes fbHooks ((23 * rest.length + 7 + f) + 22) FlatHashLifeCellState_offsetBy_prog
              ⟨34, [.ext (.iterRef 0)], ls, jhLoop, hpA⟩ =
            Jvm.runJvmRes fbHooks ((23 * rest.length + 7 + f) + 20) FlatHashLifeCellState_offsetBy_prog
              ⟨36, [], ls, jhLoop, hpA⟩ := rfl
        rw [h34_36]
        rw [fb_runRes_nonbranch (by rfl) rfl (fb_step_aload h7)]
        have h37_39 :
            Jvm.runJvmRes fbHooks ((23 * rest.length + 7 + f) + 19) FlatHashLifeCellState_offsetBy_prog
              ⟨37, [.ext (.iterRef 0)], ls, jhLoop, hpA⟩ =
            Jvm.runJvmRes fbHooks ((23 * rest.length + 7 + f) + 17) FlatHashLifeCellState_offsetBy_prog
              ⟨39, [], ls1, jhLoop, hpB⟩ := rfl
        rw [h37_39]
        rw [fb_runRes_nonbranch (by rfl) rfl (fb_step_aload (v := .heapRef 2) (by simp [ls1, Jvm.setLocal, h5]))]
        have h40_48 :
            Jvm.runJvmRes fbHooks ((23 * rest.length + 7 + f) + 16) FlatHashLifeCellState_offsetBy_prog
              ⟨40, [.heapRef 2], ls1, jhLoop, hpB⟩ =
            Jvm.runJvmRes fbHooks ((23 * rest.length + 7 + f) + 8) FlatHashLifeCellState_offsetBy_prog
              ⟨48, [.i64 c], ls2, jhLoop, hpB⟩ := rfl
        rw [h40_48]
        have hll1 : Jvm.stepInstr fbHooks (.lload 1) ⟨48, [.i64 c], ls2, jhLoop, hpB⟩ =
            Sum.inl (some ⟨49, [.i64 delta, .i64 c], ls2, jhLoop, hpB⟩) := by
          have hv : ls2 1 = .i64 delta := by simp [ls2, ls1, Jvm.setLocal, h1]
          dsimp only [Jvm.stepInstr]; rw [hv]
        rw [fb_runRes_nonbranch (by rfl) rfl hll1]
        rfl
      rw [hstep]
      exact ih acc' ls2 f
        (by simp [ls2, ls1, Jvm.setLocal, h1])
        (by simp [ls2, ls1, Jvm.setLocal, h5])
        (by simp [ls2, ls1, Jvm.setLocal, h7])
  rw [fb_runJvm_eq_runJvmRes]
  change (Jvm.runJvmRes fbHooks (23 * cells.length + 40 + extra) FlatHashLifeCellState_offsetBy_prog st0).map Prod.fst = _
  rw [show 23 * cells.length + 40 + extra = (23 * cells.length + 7 + (3 + extra)) + 30 by omega, hpre]
  obtain ⟨endSt, hres⟩ := hloop cells [] locsLoop (3 + extra) rfl rfl rfl
  rw [hres]
  rfl

theorem flat_state_offsetBy_fallback_list_equiv
    (off delta : UInt64) (rid : UInt32) (cells : List UInt64)
    (rf px py : Bool) (hfail : fitsInIntRangeModel rf px py = false)
    (cellPop : Array UInt64) (hrid_nonneg : !rid.toBitVec.slt 0#32) (hrid_lt : rid.toNat < cellPop.size) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet cells none))])
    Jvm.runJvm fbHooks (23 * cells.length + 40) FlatHashLifeCellState_offsetBy_prog
      (initFBState [(0, .heapRef addr), (1, .i64 delta)]
        { cellPop := cellPop, rootFitsFn := fun _ _ _ _ => rf,
          emitsPastXFn := fun _ _ _ => px, emitsPastYFn := fun _ _ _ => py } jh) =
    some (.ext (.cellState (fbOffsetFallbackAcc delta [] cells) none)) := by
  simpa using flat_state_offsetBy_fallback_list_equiv_extra off delta rid cells rf px py hfail
    cellPop hrid_nonneg hrid_lt 0

theorem flat_state_offsetBy_fallback_equiv (off delta c : UInt64) (rid : UInt32)
    (cellPop : Array UInt64) (hrid_nonneg : !rid.toBitVec.slt 0#32) (hrid_lt : rid.toNat < cellPop.size) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet [c] none))])
    Jvm.runJvm fbHooks 120 FlatHashLifeCellState_offsetBy_prog
      (initFBState [(0, .heapRef addr), (1, .i64 delta)]
        { cellPop := cellPop, rootFitsFn := fun _ _ _ _ => false, emitsPastXFn := fun _ _ _ => true } jh) =
    some (.ext (.cellState [addIntOffset c delta] none)) := by
  simpa [fbOffsetFallbackAcc] using
    flat_state_offsetBy_fallback_list_equiv_extra off delta rid [c] false true false rfl
      cellPop hrid_nonneg hrid_lt 57

theorem flat_state_offsetBy_fallback_twoCells_equiv (off delta c1 c2 : UInt64) (rid : UInt32)
    (hne : addIntOffset c1 delta ≠ addIntOffset c2 delta)
    (cellPop : Array UInt64) (hrid_nonneg : !rid.toBitVec.slt 0#32) (hrid_lt : rid.toNat < cellPop.size) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet [c1, c2] none))])
    Jvm.runJvm fbHooks 160 FlatHashLifeCellState_offsetBy_prog
      (initFBState [(0, .heapRef addr), (1, .i64 delta)]
        { cellPop := cellPop, rootFitsFn := fun _ _ _ _ => false, emitsPastXFn := fun _ _ _ => true } jh) =
    some (.ext (.cellState [addIntOffset c1 delta, addIntOffset c2 delta] none)) := by
  simpa [fbOffsetFallbackAcc, Ne.symm hne] using
    flat_state_offsetBy_fallback_list_equiv_extra off delta rid [c1, c2] false true false rfl
      cellPop hrid_nonneg hrid_lt 74

theorem flat_state_withCell_noop_equiv (off elem : UInt64) (rid : UInt32) (b : Bool) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))])
    Jvm.runJvm fbHooks 25 FlatHashLifeCellState_withCell_prog
      (initFBState [(0, .heapRef addr), (1, .i64 elem), (3, .i32 (if b then 1 else 0))]
        { containsOffsetFn := fun _ _ => b } jh) =
    some (.heapRef addr) := by
  cases b <;> rfl

theorem flat_state_withCell_update_equiv (arId : Nat) (off elem : UInt64) (rid : UInt32) (b : Bool)
    (toHlFn : Nat → UInt32 → UInt64 → UInt64 × FlatBridgeExt)
    (fn : UInt64 → FlatBridgeExt → UInt64 → Bool → List UInt64) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena arId))])
    Jvm.runJvm fbHooks 30 FlatHashLifeCellState_withCell_prog
      (initFBState [(0, .heapRef addr), (1, .i64 elem), (3, .i32 (if b then 1 else 0))]
        { containsOffsetFn := fun _ _ => !b, toHashLifeFn := toHlFn, withCellFn := fn } jh) =
    some (.ext (.cellState (fn (toHlFn arId rid off).1 (toHlFn arId rid off).2 elem b) none)) := by
  cases b <;> rfl

theorem flat_state_getAliveCellsInWindow_equiv (l t r b : UInt32) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance flatStateCls [])
    ∃ itAddr endSt,
      Jvm.runJvmRes fbHooks 20 FlatHashLifeCellState_getAliveCellsInWindow_prog
        (initFBState [(0, .heapRef addr), (1, .ext (.intRect l t r b))] {} jh) =
        some (.heapRef itAddr, endSt) ∧
      fbGetField? endSt.jvmHeap itAddr "$cellWindow$inlined" = some (.ext (.intRect l t r b)) :=
  ⟨1, _, rfl, rfl⟩

theorem flat_cursor_init_and_accessors_equiv (sId : Nat) (m x0 y0 : UInt64) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance cursorCls [])
    (∃ endSt,
      Jvm.runJvmRes fbHooks 20 CellCursorIterator_init_prog
        (initFBState [(0, .heapRef addr), (1, .ext (.cursorStack false sId)), (2, .null)] {} jh) =
        some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 20 CellCursorIterator_init_1_prog
        (initFBState [(0, .heapRef addr), (1, .ext (.cursorStack false sId)), (2, .null)] {} jh) =
        some (.unit, endSt)) ∧
    (let (a2, jh2) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
       (.instance cursorCls [("stack", .ext (.cursorStack false sId)), ("mask", .i64 m),
         ("x0", .i64 x0), ("y0", .i64 y0)])
     Jvm.runJvm fbHooks 10 CellCursorIterator_getStack_prog (initFBState [(0, .heapRef a2)] {} jh2) =
       some (.ext (.cursorStack false sId)) ∧
     (∃ e, Jvm.runJvmRes fbHooks 10 CellCursorIterator_setStack_prog
       (initFBState [(0, .heapRef a2), (1, .ext (.cursorStack true sId))] {} jh2) = some (.unit, e)) ∧
     Jvm.runJvm fbHooks 10 CellCursorIterator_getMask_prog (initFBState [(0, .heapRef a2)] {} jh2) =
       some (.i64 m) ∧
     (∃ e, Jvm.runJvmRes fbHooks 10 CellCursorIterator_setMask_prog
       (initFBState [(0, .heapRef a2), (1, .i64 0)] {} jh2) = some (.unit, e)) ∧
     Jvm.runJvm fbHooks 10 CellCursorIterator_getX0_prog (initFBState [(0, .heapRef a2)] {} jh2) =
       some (.i64 x0) ∧
     (∃ e, Jvm.runJvmRes fbHooks 10 CellCursorIterator_setX0_prog
       (initFBState [(0, .heapRef a2), (1, .i64 0)] {} jh2) = some (.unit, e)) ∧
     Jvm.runJvm fbHooks 10 CellCursorIterator_getY0_prog (initFBState [(0, .heapRef a2)] {} jh2) =
       some (.i64 y0) ∧
     (∃ e, Jvm.runJvmRes fbHooks 10 CellCursorIterator_setY0_prog
       (initFBState [(0, .heapRef a2), (1, .i64 0)] {} jh2) = some (.unit, e))) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨rfl, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩⟩⟩

theorem flat_cursor_hasNext_done_equiv :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance cursorCls [("stack", .ext (.cursorStack true 0)), ("mask", .i64 0),
        ("expectedCount", .ext (.boxedULong 7)), ("count", .i64 7)])
    Jvm.runJvm fbHooks 50 CellCursorIterator_hasNext_prog (initFBState [(0, .heapRef addr)] {} jh) =
    some (.i32 0) := by
  dsimp only; rw [fb_runJvm_eq_runJvmRes]; rfl

theorem flat_cursor_hasNext_nullExpectedCount_done_equiv :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance cursorCls [("stack", .ext (.cursorStack true 0)), ("mask", .i64 0),
        ("expectedCount", .null), ("count", .i64 3)])
    Jvm.runJvm fbHooks 50 CellCursorIterator_hasNext_prog (initFBState [(0, .heapRef addr)] {} jh) =
    some (.i32 0) := by
  dsimp only; rw [fb_runJvm_eq_runJvmRes]; rfl

theorem flat_cursor_hasNext_step_equiv (x0 y0 : UInt64) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance cursorCls [("stack", .ext (.cursorStack false 0)), ("mask", .i64 0),
        ("x0", .i64 0), ("y0", .i64 0), ("expectedCount", .ext (.boxedULong 1)), ("count", .i64 0)])
    ∃ endSt,
      Jvm.runJvmRes fbHooks 80 CellCursorIterator_hasNext_prog
        (initFBState [(0, .heapRef addr)]
          { cursorSteps := [(0, 0, 0, false), (16, x0, y0, true)] } jh) =
        some (.i32 1, endSt) ∧
      fbGetField? endSt.jvmHeap addr "mask" = some (.i64 16) ∧
      fbGetField? endSt.jvmHeap addr "x0" = some (.i64 x0) ∧
      fbGetField? endSt.jvmHeap addr "y0" = some (.i64 y0) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem flat_cursor_hasNext_step_exhausted_equiv :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance cursorCls [("stack", .ext (.cursorStack false 0)), ("mask", .i64 0),
        ("expectedCount", .ext (.boxedULong 5)), ("count", .i64 5)])
    Jvm.runJvm fbHooks 80 CellCursorIterator_hasNext_prog
      (initFBState [(0, .heapRef addr)] { cursorSteps := [(0, 0, 0, true)] } jh) =
    some (.i32 0) := by
  dsimp only; rw [fb_runJvm_eq_runJvmRes]; rfl

theorem flat_cursor_hasNext_expectedCount_mismatch_throws (cnt exp : UInt64) (hne : cnt ≠ exp) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance cursorCls [("stack", .ext (.cursorStack true 0)), ("mask", .i64 0),
        ("expectedCount", .ext (.boxedULong exp)), ("count", .i64 cnt)])
    Jvm.runJvmRes fbHooks 60 CellCursorIterator_hasNext_prog (initFBState [(0, .heapRef addr)] {} jh) =
    none := by
  dsimp only
  have hbeq : (cnt == exp) = false := beq_false_of_ne hne
  let hp : FlatBridgeHeap := {}
  let jh : Jvm.JvmHeap FlatBridgeExt := {
    objects := #[.instance cursorCls
      [("stack", .ext (.cursorStack true 0)), ("mask", .i64 0),
       ("expectedCount", .ext (.boxedULong exp)), ("count", .i64 cnt)]]
  }
  let st0 := initFBState [(0, .heapRef 0)] hp jh
  let stAtEq : FBState := {
    pc := 24
    stack := [.ext (.boxedULong exp), .i64 cnt]
    locals := st0.locals
    jvmHeap := jh
    heap := hp
  }
  let stAfterEq : FBState := {
    pc := 25
    stack := [.i32 0]
    locals := st0.locals
    jvmHeap := jh
    heap := hp
  }
  have hpre : Jvm.runJvmRes fbHooks 60 CellCursorIterator_hasNext_prog st0 =
      Jvm.runJvmRes fbHooks 39 CellCursorIterator_hasNext_prog stAtEq := rfl
  have heq : Jvm.runJvmRes fbHooks 39 CellCursorIterator_hasNext_prog stAtEq =
      Jvm.runJvmRes fbHooks 38 CellCursorIterator_hasNext_prog stAfterEq := by
    apply runJvmRes_invokestatic _ _ _ _ _ "kotlin/ULong" "equals-impl" "(JLjava/lang/Object;)Z" rfl
    change Sum.inl (some { stAtEq with pc := 25, stack := [Jvm.JvmVal.i32 (if cnt == exp then 1 else 0)] }) =
      Sum.inl (some stAfterEq)
    rw [hbeq]
    rfl
  change Jvm.runJvmRes fbHooks 60 CellCursorIterator_hasNext_prog st0 = none
  rw [hpre, heq]
  rfl

theorem flat_cursor_next_clearsLowestBit_equiv (mask x0 y0 cnt : UInt64)
    (hmask : mask ≠ 0) (leafFn : UInt64 → UInt64 → UInt32 → UInt64) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance cursorCls [("mask", .i64 mask), ("x0", .i64 x0), ("y0", .i64 y0), ("count", .i64 cnt)])
    ∃ endSt,
      Jvm.runJvmRes fbHooks 60 CellCursorIterator_next_prog
        (initFBState [(0, .heapRef addr)] { leafChunkKeyFn := leafFn } jh) =
        some (.i64 (keyCellModel (leafFn x0 y0 (Jvm.longNumberOfTrailingZeros mask))), endSt) ∧
      fbGetField? endSt.jvmHeap addr "mask" = some (.i64 (clearLowestBit64 mask)) ∧
      fbGetField? endSt.jvmHeap addr "count" = some (.i64 (cnt + 1)) := by
  dsimp only
  have hne : (mask != 0) = true := bne_iff_ne.mpr hmask
  let hp : FlatBridgeHeap := { leafChunkKeyFn := leafFn }
  let jh : Jvm.JvmHeap FlatBridgeExt := {
    objects := #[.instance cursorCls
      [("mask", .i64 mask), ("x0", .i64 x0), ("y0", .i64 y0), ("count", .i64 cnt)]]
  }
  let st0 := initFBState [(0, .heapRef 0)] hp jh
  let stAtHasNext : FBState := {
    pc := 1
    stack := [.heapRef 0]
    locals := st0.locals
    jvmHeap := jh
    heap := hp
  }
  let stAfterHasNext : FBState := {
    pc := 2
    stack := [.i32 1]
    locals := st0.locals
    jvmHeap := jh
    heap := hp
  }
  have h0 : Jvm.runJvmRes fbHooks 60 CellCursorIterator_next_prog st0 =
      Jvm.runJvmRes fbHooks 59 CellCursorIterator_next_prog stAtHasNext := rfl
  have h1 : Jvm.runJvmRes fbHooks 59 CellCursorIterator_next_prog stAtHasNext =
      Jvm.runJvmRes fbHooks 58 CellCursorIterator_next_prog stAfterHasNext := by
    apply runJvmRes_invokevirtual _ _ _ _ _
      "com/alexvanyo/composelife/model/CellCursorIterator" "hasNext" "()Z" rfl
    have hhn : fbHasNextCursor stAtHasNext 0 = some (some (.i32 1), jh, hp) := by
      unfold fbHasNextCursor
      have hmaskField : fbGetField? stAtHasNext.jvmHeap 0 "mask" = some (.i64 mask) := rfl
      have hisInst : isInstanceOfCls stAtHasNext.jvmHeap cursorCls 0 = true := rfl
      rw [hisInst, hmaskField]
      simp [hne, stAtHasNext]
    exact stepInvokeVirtual_cursorHasNext stAtHasNext 0 (.i32 1) jh hp rfl hhn
  change ∃ endSt, Jvm.runJvmRes fbHooks 60 CellCursorIterator_next_prog st0 =
      some (.i64 (keyCellModel (leafFn x0 y0 (Jvm.longNumberOfTrailingZeros mask))), endSt) ∧
    fbGetField? endSt.jvmHeap 0 "mask" = some (.i64 (clearLowestBit64 mask)) ∧
    fbGetField? endSt.jvmHeap 0 "count" = some (.i64 (cnt + 1))
  rw [h0, h1]
  exact ⟨_, rfl, rfl, rfl⟩

theorem flat_cursor_next1_and_remove_equiv (res : UInt64) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance cursorCls [])
    Jvm.runJvm fbHooks 15 CellCursorIterator_next_1_prog
      (initFBState [(0, .heapRef addr)] { nextResult := res } jh) = some (.ext (.boxedOffset res)) ∧
    Jvm.runJvm fbHooks 15 CellCursorIterator_remove_prog (initFBState [(0, .heapRef addr)] {} jh) = none :=
  ⟨rfl, rfl⟩

theorem flat_identityKey_equiv (id1 id2 : Nat) :
    let (a0, jh0) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance idKeyCls [])
    (∃ endSt,
      Jvm.runJvmRes fbHooks 15 IdentityKey_init_prog
        (initFBState [(0, .heapRef a0), (1, .ext (.macroCell id1))] {} jh0) = some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap a0 "node" = some (.ext (.macroCell id1))) ∧
    (let jh := ({ objects := #[
        .instance idKeyCls [("node", .ext (.macroCell id1))],
        .instance idKeyCls [("node", .ext (.macroCell id2))]
      ] } : Jvm.JvmHeap FlatBridgeExt)
     Jvm.runJvm fbHooks 10 IdentityKey_getNode_prog (initFBState [(0, .heapRef 0)] {} jh) =
       some (.ext (.macroCell id1)) ∧
     Jvm.runJvm fbHooks 10 IdentityKey_hashCode_prog (initFBState [(0, .heapRef 0)] {} jh) =
       some (.i32 (UInt32.ofNat id1)) ∧
     Jvm.runJvm fbHooks 25 IdentityKey_equals_prog (initFBState [(0, .heapRef 0), (1, .null)] {} jh) =
       some (.i32 0)) :=
  ⟨⟨_, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem flat_identityKey_equals_nonNull_equiv (id1 id2 : Nat) :
    let jh := ({ objects := #[
      .instance idKeyCls [("node", .ext (.macroCell id1))],
      .instance idKeyCls [("node", .ext (.macroCell id2))],
      .instance flatStateCls []
    ] } : Jvm.JvmHeap FlatBridgeExt)
    (∃ endSt,
      Jvm.runJvmRes fbHooks 25 IdentityKey_equals_prog (initFBState [(0, .heapRef 0), (1, .heapRef 1)] {} jh) =
        some (.i32 (if id2 == id1 then 1 else 0), endSt)) ∧
    Jvm.runJvm fbHooks 25 IdentityKey_equals_prog (initFBState [(0, .heapRef 0), (1, .heapRef 2)] {} jh) =
      some (.i32 0) := by
  dsimp only
  refine ⟨?_, rfl⟩
  cases h : (id2 == id1) with
  | true =>
    have heq : id2 = id1 := eq_of_beq h
    subst heq
    simp only [ite_true]
    let jh := ({ objects := #[
      .instance idKeyCls [("node", .ext (.macroCell id2))],
      .instance idKeyCls [("node", .ext (.macroCell id2))],
      .instance flatStateCls []
    ] } : Jvm.JvmHeap FlatBridgeExt)
    let st0 := initFBState [(0, .heapRef 0), (1, .heapRef 1)] {} jh
    let stAtCmp : FBState := {
      pc := 8
      stack := [.ext (.macroCell id2), .ext (.macroCell id2)]
      locals := st0.locals
      jvmHeap := jh
      heap := {}
    }
    have hpre : Jvm.runJvmRes fbHooks 25 IdentityKey_equals_prog st0 =
        Jvm.runJvmRes fbHooks 17 IdentityKey_equals_prog stAtCmp := rfl
    have hcmp : Jvm.runJvmRes fbHooks 17 IdentityKey_equals_prog stAtCmp =
        Jvm.runJvmRes fbHooks 16 IdentityKey_equals_prog { stAtCmp with pc := 9, stack := [] } :=
      runJvmRes_if_acmpne_eq fbHooks 16 11 IdentityKey_equals_prog stAtCmp
        (.ext (.macroCell id2)) (.ext (.macroCell id2)) [] rfl rfl
        (congrArg some (beq_self_eq_true id2))
    change ∃ endSt, Jvm.runJvmRes fbHooks 25 IdentityKey_equals_prog st0 = some (.i32 1, endSt)
    rw [hpre, hcmp]
    exact ⟨_, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    let jh := ({ objects := #[
      .instance idKeyCls [("node", .ext (.macroCell id1))],
      .instance idKeyCls [("node", .ext (.macroCell id2))],
      .instance flatStateCls []
    ] } : Jvm.JvmHeap FlatBridgeExt)
    let st0 := initFBState [(0, .heapRef 0), (1, .heapRef 1)] {} jh
    let stAtCmp : FBState := {
      pc := 8
      stack := [.ext (.macroCell id1), .ext (.macroCell id2)]
      locals := st0.locals
      jvmHeap := jh
      heap := {}
    }
    have hpre : Jvm.runJvmRes fbHooks 25 IdentityKey_equals_prog st0 =
        Jvm.runJvmRes fbHooks 17 IdentityKey_equals_prog stAtCmp := rfl
    have hcmp : Jvm.runJvmRes fbHooks 17 IdentityKey_equals_prog stAtCmp =
        Jvm.runJvmRes fbHooks 16 IdentityKey_equals_prog { stAtCmp with pc := 11, stack := [] } :=
      runJvmRes_if_acmpne_ne fbHooks 16 11 IdentityKey_equals_prog stAtCmp
        (.ext (.macroCell id2)) (.ext (.macroCell id1)) [] rfl rfl
        (congrArg some h)
    change ∃ endSt, Jvm.runJvmRes fbHooks 25 IdentityKey_equals_prog st0 = some (.i32 0, endSt)
    rw [hpre, hcmp]
    exact ⟨_, rfl⟩

-- ============================================================================
-- Generalized Cursor, Bottom-Up Quadtree, AllCellsIterator, WindowCellsIterator
-- ============================================================================

/-- `CellCursorIterator.next()` throws `NoSuchElementException` (`none`) when `hasNext()` returns `false`
(`mask = 0`, cursor `stack` done, and `expectedCount` either `null` or matching `count`). -/
theorem flat_cursor_next_empty_throws (x0 y0 cnt : UInt64) (sId : Nat) (useExp : Bool) :
    let expV : FBVal := if useExp then .ext (.boxedULong cnt) else .null
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance cursorCls [("stack", .ext (.cursorStack true sId)), ("expectedCount", expV),
        ("mask", .i64 0), ("x0", .i64 x0), ("y0", .i64 y0), ("count", .i64 cnt)])
    Jvm.runJvmRes fbHooks 20 CellCursorIterator_next_prog (initFBState [(0, .heapRef addr)] {} jh) = none := by
  cases useExp with
  | false => rfl
  | true =>
    dsimp only
    let jh : Jvm.JvmHeap FlatBridgeExt := {
      objects := #[.instance cursorCls [("stack", .ext (.cursorStack true sId)),
        ("expectedCount", .ext (.boxedULong cnt)), ("mask", .i64 0), ("x0", .i64 x0),
        ("y0", .i64 y0), ("count", .i64 cnt)]]
    }
    let st0 := initFBState [(0, .heapRef 0)] {} jh
    let stAtHasNext : FBState := { pc := 1, stack := [.heapRef 0], locals := st0.locals, jvmHeap := jh, heap := {} }
    let stAfterHasNext : FBState := { pc := 2, stack := [.i32 0], locals := st0.locals, jvmHeap := jh, heap := {} }
    have h0 : Jvm.runJvmRes fbHooks 20 CellCursorIterator_next_prog st0 =
        Jvm.runJvmRes fbHooks 19 CellCursorIterator_next_prog stAtHasNext := rfl
    have h1 : Jvm.runJvmRes fbHooks 19 CellCursorIterator_next_prog stAtHasNext =
        Jvm.runJvmRes fbHooks 18 CellCursorIterator_next_prog stAfterHasNext := by
      apply runJvmRes_invokevirtual _ _ _ _ _
        "com/alexvanyo/composelife/model/CellCursorIterator" "hasNext" "()Z" rfl
      have hhn : fbHasNextCursor stAtHasNext 0 = some (some (.i32 0), jh, {}) := by
        unfold fbHasNextCursor
        have hisInst : isInstanceOfCls stAtHasNext.jvmHeap cursorCls 0 = true := rfl
        have hmaskField : fbGetField? stAtHasNext.jvmHeap 0 "mask" = some (.i64 0) := rfl
        have hstkField : fbGetField? stAtHasNext.jvmHeap 0 "stack" = some (.ext (.cursorStack true sId)) := rfl
        have hexpField : fbGetField? stAtHasNext.jvmHeap 0 "expectedCount" = some (.ext (.boxedULong cnt)) := rfl
        have hcntField : fbGetField? stAtHasNext.jvmHeap 0 "count" = some (.i64 cnt) := rfl
        rw [hisInst, hmaskField, hstkField, hexpField, hcntField]
        simp [stAtHasNext]
      exact stepInvokeVirtual_cursorHasNext stAtHasNext 0 (.i32 0) jh {} rfl hhn
    change Jvm.runJvmRes fbHooks 20 CellCursorIterator_next_prog st0 = none
    rw [h0, h1]
    rfl

/-- Pure specification of `CellCursorIterator.hasNext()` looping over an arbitrary sequence of `step()`
transitions until either a non-zero `mask` is found or the cursor stack becomes `done`. -/
def cursorHasNextSpec (mask x0 y0 : UInt64) (done : Bool) :
    List (UInt64 × UInt64 × UInt64 × Bool) → Bool × UInt64 × UInt64 × UInt64
  | [] =>
    if mask != 0 then (true, mask, x0, y0)
    else if done then (false, 0, x0, y0)
    else (false, 0, 0, 0)
  | (m', x', y', d') :: rest =>
    if mask != 0 then (true, mask, x0, y0)
    else if done then (false, 0, x0, y0)
    else cursorHasNextSpec m' x' y' d' rest

private theorem runJvmRes_ifne_branch {Ext Heap : Type} (H : Jvm.JvmHooks Ext Heap) (fuel target : Nat)
    (prog : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap) (v : UInt32) (rest : List (Jvm.JvmVal Ext))
    (hpc : prog[st.pc]? = some (.ifne target))
    (hstk : st.stack = .i32 v :: rest)
    (hiz : H.isZero? (.i32 v) = some false) :
    Jvm.runJvmRes H (fuel + 1) prog st = Jvm.runJvmRes H fuel prog { st with pc := target, stack := rest } := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hpc]; dsimp only; rw [hstk]; dsimp only; rw [hiz]

private theorem runJvmRes_ifeq_fallthrough {Ext Heap : Type} (H : Jvm.JvmHooks Ext Heap) (fuel target : Nat)
    (prog : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap) (v : UInt32) (rest : List (Jvm.JvmVal Ext))
    (hpc : prog[st.pc]? = some (.ifeq target))
    (hstk : st.stack = .i32 v :: rest)
    (hiz : H.isZero? (.i32 v) = some false) :
    Jvm.runJvmRes H (fuel + 1) prog st = Jvm.runJvmRes H fuel prog { st with pc := st.pc + 1, stack := rest } := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hpc]; dsimp only; rw [hstk]; dsimp only; rw [hiz]

private theorem runJvmRes_ifge_branch {Ext Heap : Type} (H : Jvm.JvmHooks Ext Heap) (fuel target : Nat)
    (prog : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap) (v : UInt32) (rest : List (Jvm.JvmVal Ext))
    (hpc : prog[st.pc]? = some (.ifge target))
    (hstk : st.stack = .i32 v :: rest)
    (hge : (0#32 : BitVec 32).sle v.toBitVec = true) :
    Jvm.runJvmRes H (fuel + 1) prog st = Jvm.runJvmRes H fuel prog { st with pc := target, stack := rest } := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hpc]; dsimp only; rw [hstk]; dsimp only [Jvm.JvmVal.asI32?]; rw [hge]; rfl

private theorem runJvmRes_if_icmpne_branch {Ext Heap : Type} (H : Jvm.JvmHooks Ext Heap) (fuel target : Nat)
    (prog : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap) (a b : UInt32) (rest : List (Jvm.JvmVal Ext))
    (hpc : prog[st.pc]? = some (.if_icmpne target))
    (hstk : st.stack = .i32 b :: .i32 a :: rest)
    (hne : (a == b) = false) :
    Jvm.runJvmRes H (fuel + 1) prog st = Jvm.runJvmRes H fuel prog { st with pc := target, stack := rest } := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hpc]; dsimp only; rw [hstk]; dsimp only [Jvm.JvmVal.asI32?]; rw [hne]; rfl

private theorem fb_cursor_hasNext_nonZero_exit (mask x0 y0 cnt : UInt64) (hm : mask ≠ 0)
    (done : Bool) (sId : Nat) (expVal : FBVal) (steps : List (UInt64 × UInt64 × UInt64 × Bool)) (extra : Nat) :
    let jh : Jvm.JvmHeap FlatBridgeExt := { objects := #[.instance cursorCls
      [("stack", .ext (.cursorStack done sId)), ("y0", .i64 y0), ("x0", .i64 x0), ("mask", .i64 mask),
       ("expectedCount", expVal), ("count", .i64 cnt)]] }
    let hp : FlatBridgeHeap := { cursorSteps := steps }
    let st0 := initFBState [(0, .heapRef 0)] hp jh
    ∃ endSt,
      Jvm.runJvmRes fbHooks (extra + 20) CellCursorIterator_hasNext_prog st0 = some (.i32 1, endSt) ∧
      fbGetField? endSt.jvmHeap 0 "mask" = some (.i64 mask) ∧
      fbGetField? endSt.jvmHeap 0 "x0" = some (.i64 x0) ∧
      fbGetField? endSt.jvmHeap 0 "y0" = some (.i64 y0) := by
  dsimp only
  let jh : Jvm.JvmHeap FlatBridgeExt := { objects := #[.instance cursorCls
    [("stack", .ext (.cursorStack done sId)), ("y0", .i64 y0), ("x0", .i64 x0), ("mask", .i64 mask),
     ("expectedCount", expVal), ("count", .i64 cnt)]] }
  let hp : FlatBridgeHeap := { cursorSteps := steps }
  let st0 := initFBState [(0, .heapRef 0)] hp jh
  have hiz : fbHooks.isZero? (.i32 (fbLcmp mask 0)) = some false := by
    rw [fb_isZero_i32, beq_false_of_ne (fbLcmp_zero_ne_zero hm)]
  have h0 : Jvm.runJvmRes fbHooks (extra + 20) CellCursorIterator_hasNext_prog st0 =
      Jvm.runJvmRes fbHooks (extra + 16) CellCursorIterator_hasNext_prog
        ⟨4, [.i32 (fbLcmp mask 0)], st0.locals, jh, hp⟩ := rfl
  have h4 : Jvm.runJvmRes fbHooks (extra + 16) CellCursorIterator_hasNext_prog
      ⟨4, [.i32 (fbLcmp mask 0)], st0.locals, jh, hp⟩ =
      Jvm.runJvmRes fbHooks (extra + 15) CellCursorIterator_hasNext_prog
        ⟨12, [], st0.locals, jh, hp⟩ :=
    runJvmRes_ifne_branch fbHooks (extra + 15) 12 _ _ _ [] rfl rfl hiz
  have h12 : Jvm.runJvmRes fbHooks (extra + 15) CellCursorIterator_hasNext_prog
      ⟨12, [], st0.locals, jh, hp⟩ =
      Jvm.runJvmRes fbHooks (extra + 11) CellCursorIterator_hasNext_prog
        ⟨16, [.i32 (fbLcmp mask 0)], st0.locals, jh, hp⟩ := rfl
  have h16 : Jvm.runJvmRes fbHooks (extra + 11) CellCursorIterator_hasNext_prog
      ⟨16, [.i32 (fbLcmp mask 0)], st0.locals, jh, hp⟩ =
      Jvm.runJvmRes fbHooks (extra + 10) CellCursorIterator_hasNext_prog
        ⟨31, [], st0.locals, jh, hp⟩ :=
    runJvmRes_ifne_branch fbHooks (extra + 10) 31 _ _ _ [] rfl rfl hiz
  have h31 : Jvm.runJvmRes fbHooks (extra + 10) CellCursorIterator_hasNext_prog
      ⟨31, [], st0.locals, jh, hp⟩ =
      Jvm.runJvmRes fbHooks (extra + 6) CellCursorIterator_hasNext_prog
        ⟨35, [.i32 (fbLcmp mask 0)], st0.locals, jh, hp⟩ := rfl
  have h35 : Jvm.runJvmRes fbHooks (extra + 6) CellCursorIterator_hasNext_prog
      ⟨35, [.i32 (fbLcmp mask 0)], st0.locals, jh, hp⟩ =
      Jvm.runJvmRes fbHooks (extra + 5) CellCursorIterator_hasNext_prog
        ⟨36, [], st0.locals, jh, hp⟩ :=
    runJvmRes_ifeq_fallthrough fbHooks (extra + 5) 38 _ _ _ [] rfl rfl hiz
  have h36 : Jvm.runJvmRes fbHooks (extra + 5) CellCursorIterator_hasNext_prog
      ⟨36, [], st0.locals, jh, hp⟩ = some (.i32 1, ⟨39, [.i32 1], st0.locals, jh, hp⟩) := rfl
  refine ⟨⟨39, [.i32 1], st0.locals, jh, hp⟩, ?_, rfl, rfl, rfl⟩
  rw [h0, h4, h12, h16, h31, h35, h36]

private def fbExpVal : Option UInt64 → FBVal
  | none => .null
  | some v => .ext (.boxedULong v)

private theorem fb_cursor_hasNext_done_exit (x0 y0 cnt : UInt64) (sId : Nat)
    (exp : Option UInt64) (hexp : exp = none ∨ exp = some cnt)
    (steps : List (UInt64 × UInt64 × UInt64 × Bool)) (extra : Nat) :
    let jh : Jvm.JvmHeap FlatBridgeExt := { objects := #[.instance cursorCls
      [("stack", .ext (.cursorStack true sId)), ("y0", .i64 y0), ("x0", .i64 x0), ("mask", .i64 0),
       ("expectedCount", fbExpVal exp), ("count", .i64 cnt)]] }
    let hp : FlatBridgeHeap := { cursorSteps := steps }
    let st0 := initFBState [(0, .heapRef 0)] hp jh
    ∃ endSt,
      Jvm.runJvmRes fbHooks (extra + 30) CellCursorIterator_hasNext_prog st0 = some (.i32 0, endSt) ∧
      fbGetField? endSt.jvmHeap 0 "mask" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 0 "x0" = some (.i64 x0) ∧
      fbGetField? endSt.jvmHeap 0 "y0" = some (.i64 y0) := by
  dsimp only
  rcases hexp with rfl | rfl
  · exact ⟨_, rfl, rfl, rfl, rfl⟩
  · let jh : Jvm.JvmHeap FlatBridgeExt := { objects := #[.instance cursorCls
      [("stack", .ext (.cursorStack true sId)), ("y0", .i64 y0), ("x0", .i64 x0), ("mask", .i64 0),
       ("expectedCount", .ext (.boxedULong cnt)), ("count", .i64 cnt)]] }
    let hp : FlatBridgeHeap := { cursorSteps := steps }
    let st0 := initFBState [(0, .heapRef 0)] hp jh
    have hpre : Jvm.runJvmRes fbHooks (extra + 30) CellCursorIterator_hasNext_prog st0 =
        Jvm.runJvmRes fbHooks (extra + 9) CellCursorIterator_hasNext_prog
          ⟨24, [.ext (.boxedULong cnt), .i64 cnt], st0.locals, jh, hp⟩ := rfl
    have heq : Jvm.runJvmRes fbHooks (extra + 9) CellCursorIterator_hasNext_prog
        ⟨24, [.ext (.boxedULong cnt), .i64 cnt], st0.locals, jh, hp⟩ =
        Jvm.runJvmRes fbHooks (extra + 8) CellCursorIterator_hasNext_prog
          ⟨25, [.i32 1], st0.locals, jh, hp⟩ := by
      rw [show extra + 9 = (extra + 8) + 1 by omega]
      apply runJvmRes_invokestatic _ _ _ _ _ "kotlin/ULong" "equals-impl" "(JLjava/lang/Object;)Z" rfl
      change Sum.inl (some ⟨25, [.i32 (if cnt == cnt then 1 else 0)], st0.locals, jh, hp⟩) =
        Sum.inl (some (⟨25, [.i32 1], st0.locals, jh, hp⟩ : FBState))
      simp only [beq_self_eq_true, ↓reduceIte]
    have htail : Jvm.runJvmRes fbHooks (extra + 8) CellCursorIterator_hasNext_prog
        ⟨25, [.i32 1], st0.locals, jh, hp⟩ =
        some (.i32 0, ⟨39, [.i32 0], st0.locals, jh, hp⟩) := rfl
    refine ⟨⟨39, [.i32 0], st0.locals, jh, hp⟩, ?_, rfl, rfl, rfl⟩
    dsimp only [fbExpVal]
    rw [hpre, heq, htail]

/-- Universally quantified inductive equivalence for `CellCursorIterator.hasNext()` over an arbitrary
list of `step()` transitions `steps` (any number of zero-mask steps before finding a non-zero mask
or reaching `done = true`), with either `expectedCount = null` or matching `expectedCount = some cnt`. -/
theorem flat_cursor_hasNext_inductive_equiv
    (steps : List (UInt64 × UInt64 × UInt64 × Bool)) :
    ∀ (mask x0 y0 cnt : UInt64) (done : Bool) (sId : Nat)
      (exp : Option UInt64), exp = none ∨ exp = some cnt → ∀ (extra : Nat),
    let jh : Jvm.JvmHeap FlatBridgeExt := { objects := #[.instance cursorCls
      [("stack", .ext (.cursorStack done sId)), ("y0", .i64 y0), ("x0", .i64 x0), ("mask", .i64 mask),
       ("expectedCount", fbExpVal exp), ("count", .i64 cnt)]] }
    let spec := cursorHasNextSpec mask x0 y0 done steps
    ∃ endSt,
      Jvm.runJvmRes fbHooks (12 * steps.length + 45 + extra) CellCursorIterator_hasNext_prog
        (initFBState [(0, .heapRef 0)] { cursorSteps := steps } jh) =
        some (.i32 (if spec.1 then 1 else 0), endSt) ∧
      fbGetField? endSt.jvmHeap 0 "mask" = some (.i64 spec.2.1) ∧
      fbGetField? endSt.jvmHeap 0 "x0" = some (.i64 spec.2.2.1) ∧
      fbGetField? endSt.jvmHeap 0 "y0" = some (.i64 spec.2.2.2) := by
  induction steps with
  | nil =>
    intro mask x0 y0 cnt done sId exp hexp extra
    dsimp only [List.length_nil, Nat.mul_zero, Nat.zero_add, cursorHasNextSpec]
    by_cases hm : mask = 0
    · subst hm
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases done with
      | true =>
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [show 45 + extra = (extra + 15) + 30 by omega]
        exact fb_cursor_hasNext_done_exit x0 y0 cnt sId exp hexp [] (extra + 15)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep : Jvm.runJvmRes fbHooks (45 + extra) CellCursorIterator_hasNext_prog
            (initFBState [(0, .heapRef 0)] { cursorSteps := [] }
              { objects := #[.instance cursorCls
                [("stack", .ext (.cursorStack false sId)), ("y0", .i64 y0), ("x0", .i64 x0), ("mask", .i64 0),
                 ("expectedCount", fbExpVal exp), ("count", .i64 cnt)]] }) =
            Jvm.runJvmRes fbHooks ((extra + 3) + 30) CellCursorIterator_hasNext_prog
              (initFBState [(0, .heapRef 0)] { cursorSteps := [] }
                { objects := #[.instance cursorCls
                  [("stack", .ext (.cursorStack true (sId + 1))), ("y0", .i64 0), ("x0", .i64 0), ("mask", .i64 0),
                   ("expectedCount", fbExpVal exp), ("count", .i64 cnt)]] }) := by
          rw [show 45 + extra = ((extra + 3) + 30) + 12 by omega]; rfl
        rw [show 0 + 45 + extra = 45 + extra by omega, hstep]
        exact fb_cursor_hasNext_done_exit 0 0 cnt (sId + 1) exp hexp [] (extra + 3)
    · have hne : (mask != 0) = true := bne_iff_ne.mpr hm
      simp only [hne, ↓reduceIte]
      rw [show 0 + 45 + extra = (extra + 25) + 20 by omega]
      exact fb_cursor_hasNext_nonZero_exit mask x0 y0 cnt hm done sId _ [] (extra + 25)
  | cons hd rest ih =>
    rcases hd with ⟨m', x', y', d'⟩
    intro mask x0 y0 cnt done sId exp hexp extra
    dsimp only [List.length_cons, cursorHasNextSpec]
    by_cases hm : mask = 0
    · subst hm
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases done with
      | true =>
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [show 12 * (rest.length + 1) + 45 + extra = (12 * rest.length + 27 + extra) + 30 by omega]
        exact fb_cursor_hasNext_done_exit x0 y0 cnt sId exp hexp ((m', x', y', d') :: rest) _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep : Jvm.runJvmRes fbHooks (12 * (rest.length + 1) + 45 + extra) CellCursorIterator_hasNext_prog
            (initFBState [(0, .heapRef 0)] { cursorSteps := (m', x', y', d') :: rest }
              { objects := #[.instance cursorCls
                [("stack", .ext (.cursorStack false sId)), ("y0", .i64 y0), ("x0", .i64 x0), ("mask", .i64 0),
                 ("expectedCount", fbExpVal exp), ("count", .i64 cnt)]] }) =
            Jvm.runJvmRes fbHooks (12 * rest.length + 45 + extra) CellCursorIterator_hasNext_prog
              (initFBState [(0, .heapRef 0)] { cursorSteps := rest }
                { objects := #[.instance cursorCls
                  [("stack", .ext (.cursorStack d' (sId + 1))), ("y0", .i64 y'), ("x0", .i64 x'), ("mask", .i64 m'),
                   ("expectedCount", fbExpVal exp), ("count", .i64 cnt)]] }) := by
          rw [show 12 * (rest.length + 1) + 45 + extra = (12 * rest.length + 45 + extra) + 12 by omega]; rfl
        rw [hstep]
        exact ih m' x' y' cnt d' (sId + 1) exp hexp extra
    · have hne : (mask != 0) = true := bne_iff_ne.mpr hm
      simp only [hne, ↓reduceIte]
      rw [show 12 * (rest.length + 1) + 45 + extra = (12 * rest.length + 37 + extra) + 20 by omega]
      exact fb_cursor_hasNext_nonZero_exit mask x0 y0 cnt hm done sId _ ((m', x', y', d') :: rest) _

private theorem fb_list_set_append_replicate (done : List UInt64) (c : UInt64) (rest : List UInt64)
    (h : done.length < (done.map cellKeyOfModel ++ List.replicate (rest.length + 1) 0).toArray.size) :
    (done.map cellKeyOfModel ++ List.replicate (rest.length + 1) 0).toArray.set done.length (cellKeyOfModel c) h =
      ((done ++ [c]).map cellKeyOfModel ++ List.replicate rest.length 0).toArray := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_set]
    change (if done.length = i then cellKeyOfModel c
      else (done.map cellKeyOfModel ++ List.replicate (rest.length + 1) 0)[i]'(by simpa using hi1)) =
      ((done ++ [c]).map cellKeyOfModel ++ List.replicate rest.length 0)[i]'(by simpa using hi2)
    by_cases heq : done.length = i
    · subst heq
      simp only [↓reduceIte, List.map_append, List.map_singleton, List.append_assoc]
      rw [List.getElem_append_right (by simp)]
      simp
    · simp only [heq, ↓reduceIte, List.map_append, List.map_singleton, List.append_assoc]
      by_cases hlt : i < done.length
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_append_left (by simp [hlt])]
      · have hgt : done.length < i := by omega
        rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_right (by simp; omega)]
        simp

private theorem fb_u32_ofNat_nonneg (n : Nat) (hn : n < 2147483647) :
    (UInt32.ofNat n).toBitVec.slt 0#32 = false ∧ (0#32 : BitVec 32).sle (UInt32.ofNat n).toBitVec = true := by
  have hnat : (UInt32.ofNat n).toNat = n := by change n % 4294967296 = n; omega
  have hbv : (UInt32.ofNat n).toBitVec.toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [UInt32.toNat_toBitVec, hnat]
    rw [ite_eq_left (by omega)]
  refine ⟨?_, ?_⟩
  · rw [BitVec.slt_eq_decide, hbv]; simp
  · rw [BitVec.sle_eq_decide, hbv]; simp

private theorem fb_buildQuadtree_loop
    (cellsFn : Array UInt64 → UInt64 × UInt64 × Nat)
    (dagFn : Nat → UInt64 → FlatBridgeExt → Option (UInt64 × UInt32)) :
    ∀ (rem done : List UInt64) (locs : Nat → FBVal) (extra : Nat),
      done.length + rem.length < 2147483647 →
      locs 3 = .heapRef 0 →
      locs 6 = .i32 (UInt32.ofNat done.length) →
      locs 7 = .ext (.iterRef 0) →
      let jh : Jvm.JvmHeap FlatBridgeExt := { objects := #[.longArray
        (done.map cellKeyOfModel ++ List.replicate rem.length 0).toArray] }
      let hp : FlatBridgeHeap := {
        internDagFn := dagFn, cellsToMacroCellFn := cellsFn,
        iters := [(0, rem.map (fun p => .ext (.boxedOffset p)))], nextIterId := 1 }
      ∃ locs',
        (∀ i, i ≤ 5 → locs' i = locs i) ∧
        Jvm.runJvmRes fbHooks (27 * rem.length + 3 + extra) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨32, [], locs, jh, hp⟩ =
        Jvm.runJvmRes fbHooks extra FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨60, [], locs',
            { objects := #[.longArray ((done ++ rem).map cellKeyOfModel).toArray] },
            { internDagFn := dagFn, cellsToMacroCellFn := cellsFn, iters := [(0, [])], nextIterId := 1 }⟩ := by
  intro rem
  induction rem with
  | nil =>
    intro done locs extra _ _ _ hl7
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.replicate_zero, List.append_nil, List.map_nil]
    refine ⟨locs, fun _ _ => rfl, ?_⟩
    rw [show 3 + extra = extra + 3 by omega]
    have h32 : Jvm.runJvmRes fbHooks (extra + 3) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
        ⟨32, [], locs, { objects := #[.longArray (done.map cellKeyOfModel).toArray] },
          { internDagFn := dagFn, cellsToMacroCellFn := cellsFn, iters := [(0, [])], nextIterId := 1 }⟩ =
        Jvm.runJvmRes fbHooks (extra + 2) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨33, [.ext (.iterRef 0)], locs, { objects := #[.longArray (done.map cellKeyOfModel).toArray] },
            { internDagFn := dagFn, cellsToMacroCellFn := cellsFn, iters := [(0, [])], nextIterId := 1 }⟩ :=
      fb_runRes_nonbranch rfl rfl (fb_step_aload hl7)
    rw [h32]; rfl
  | cons c rest ih =>
    intro done locs extra hlen hl3 hl6 hl7
    dsimp only [List.length_cons, List.map_cons]
    have hlen' : done.length + (rest.length + 1) < 2147483647 := by simpa using hlen
    let arr0 := (done.map cellKeyOfModel ++ List.replicate (rest.length + 1) 0).toArray
    let jh0 : Jvm.JvmHeap FlatBridgeExt := { objects := #[.longArray arr0] }
    let hp0 : FlatBridgeHeap := {
      internDagFn := dagFn, cellsToMacroCellFn := cellsFn,
      iters := [(0, .ext (.boxedOffset c) :: rest.map (fun p => .ext (.boxedOffset p)))], nextIterId := 1 }
    let hp1 : FlatBridgeHeap := {
      internDagFn := dagFn, cellsToMacroCellFn := cellsFn,
      iters := [(0, rest.map (fun p => .ext (.boxedOffset p)))], nextIterId := 1 }
    have hidxNat : (UInt32.ofNat done.length).toNat = done.length := by
      change done.length % 4294967296 = done.length; omega
    have ⟨hnotNeg, hge0⟩ := fb_u32_ofNat_nonneg done.length (by omega)
    have hltArr : (UInt32.ofNat done.length).toNat < arr0.size := by
      rw [hidxNat]; dsimp only [arr0]; simp
    have hidxSucc : UInt32.ofNat done.length + 1 = UInt32.ofNat (done ++ [c]).length := by
      apply u32_eq_of_toNat_eq
      simp only [UInt32.toNat_add, hidxNat, List.length_append, List.length_singleton]
      change (done.length + 1) % 4294967296 = (done.length + 1) % 4294967296; rfl
    let locs42 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 8 (.ext (.boxedOffset c)))
      6 (.i32 (UInt32.ofNat done.length + 1))) 9 (.i32 (UInt32.ofNat done.length))
    -- Step PC 32 -> 42 (10 steps)
    have h32_42 (f : Nat) :
        Jvm.runJvmRes fbHooks (f + 10) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog ⟨32, [], locs, jh0, hp0⟩ =
        Jvm.runJvmRes fbHooks f FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨42, [.i32 (UInt32.ofNat done.length)], locs42, jh0, hp1⟩ := by
      rw [show f + 10 = (f + 9) + 1 by omega, fb_runRes_nonbranch rfl rfl (fb_step_aload hl7)]
      rw [show f + 9 = (f + 6) + 3 by omega]
      have h33_36 : Jvm.runJvmRes fbHooks ((f + 6) + 3) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨33, [.ext (.iterRef 0)], locs, jh0, hp0⟩ =
          Jvm.runJvmRes fbHooks (f + 6) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
            ⟨36, [.ext (.iterRef 0)], locs, jh0, hp0⟩ := by
        rw [show (f + 6) + 3 = (f + 7) + 2 by omega]
        change Jvm.runJvmRes fbHooks (f + 7) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
            ⟨35, [], locs, jh0, hp0⟩ = _
        exact fb_runRes_nonbranch rfl rfl (fb_step_aload hl7)
      rw [h33_36]
      rw [show f + 6 = (f + 4) + 2 by omega]
      have h36_38 : Jvm.runJvmRes fbHooks ((f + 4) + 2) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨36, [.ext (.iterRef 0)], locs, jh0, hp0⟩ =
          Jvm.runJvmRes fbHooks (f + 4) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
            ⟨38, [], Jvm.setLocal locs 8 (.ext (.boxedOffset c)), jh0, hp1⟩ := rfl
      rw [h36_38]
      have hl6' : Jvm.setLocal locs 8 (.ext (.boxedOffset c)) 6 = .i32 (UInt32.ofNat done.length) := by
        simp [Jvm.setLocal, hl6]
      rw [show f + 4 = (f + 3) + 1 by omega, fb_runRes_nonbranch rfl rfl (fb_step_iload hl6')]
      have hiinc : Jvm.stepInstr fbHooks (.iinc 6 1)
          ⟨39, [.i32 (UInt32.ofNat done.length)], Jvm.setLocal locs 8 (.ext (.boxedOffset c)), jh0, hp1⟩ =
          Sum.inl (some ⟨40, [.i32 (UInt32.ofNat done.length)],
            Jvm.setLocal (Jvm.setLocal locs 8 (.ext (.boxedOffset c))) 6 (.i32 (UInt32.ofNat done.length + 1)),
            jh0, hp1⟩) := by
        unfold Jvm.stepInstr; simp only [hl6']; rfl
      rw [show f + 3 = (f + 2) + 1 by omega, fb_runRes_nonbranch rfl rfl hiinc]
      rfl
    -- Step PC 42 -> 44 (1 step, ifge taken)
    have h42_44 (f : Nat) :
        Jvm.runJvmRes fbHooks (f + 1) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨42, [.i32 (UInt32.ofNat done.length)], locs42, jh0, hp1⟩ =
        Jvm.runJvmRes fbHooks f FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨44, [], locs42, jh0, hp1⟩ :=
      runJvmRes_ifge_branch fbHooks f 44 _ _ _ [] rfl rfl hge0
    -- Step PC 44 -> 32 (16 steps)
    let locs56 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs42 10 (.i64 c))
      12 (.i32 (UInt32.ofNat done.length))) 13 (.i32 0)
    let jh1 : Jvm.JvmHeap FlatBridgeExt := { objects := #[.longArray
      ((done ++ [c]).map cellKeyOfModel ++ List.replicate rest.length 0).toArray] }
    have h44_32 (f : Nat) :
        Jvm.runJvmRes fbHooks (f + 16) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨44, [], locs42, jh0, hp1⟩ =
        Jvm.runJvmRes fbHooks f FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨32, [], locs56, jh1, hp1⟩ := by
      rw [show f + 16 = (f + 8) + 8 by omega]
      have h44_52 : Jvm.runJvmRes fbHooks ((f + 8) + 8) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨44, [], locs42, jh0, hp1⟩ =
          Jvm.runJvmRes fbHooks (f + 8) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
            ⟨52, [], locs56, jh0, hp1⟩ := rfl
      rw [h44_52]
      have hl3' : locs56 3 = .heapRef 0 := by simp [locs56, locs42, Jvm.setLocal, hl3]
      rw [show f + 8 = (f + 7) + 1 by omega, fb_runRes_nonbranch rfl rfl (fb_step_aload hl3')]
      rw [show f + 7 = (f + 4) + 3 by omega]
      have h53_56 : Jvm.runJvmRes fbHooks ((f + 4) + 3) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨53, [.heapRef 0], locs56, jh0, hp1⟩ =
          Jvm.runJvmRes fbHooks (f + 4) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
            ⟨56, [.i64 (cellKeyOfModel c), .i32 (UInt32.ofNat done.length), .heapRef 0], locs56, jh0, hp1⟩ := rfl
      rw [h53_56]
      have hset : Jvm.stepInstr fbHooks
          (.invokestatic "kotlin/ULongArray" "set-k8EXiF4" "([JIJ)V")
          ⟨56, [.i64 (cellKeyOfModel c), .i32 (UInt32.ofNat done.length), .heapRef 0], locs56, jh0, hp1⟩ =
          Sum.inl (some ⟨57, [], locs56, jh1, hp1⟩) := by
        have hcond : !(UInt32.ofNat done.length).toBitVec.slt 0#32 ∧ (UInt32.ofNat done.length).toNat < arr0.size :=
          ⟨by simp [hnotNeg], hltArr⟩
        have hinv : fbInvokeStatic
            ⟨56, [.i64 (cellKeyOfModel c), .i32 (UInt32.ofNat done.length), .heapRef 0], locs56, jh0, hp1⟩
            "kotlin/ULongArray" "set-k8EXiF4" "([JIJ)V"
            [.heapRef 0, .i32 (UInt32.ofNat done.length), .i64 (cellKeyOfModel c)] =
            some (none, jh1, hp1) := by
          change (if h : !(UInt32.ofNat done.length).toBitVec.slt 0#32 ∧ (UInt32.ofNat done.length).toNat < arr0.size then
            some (none, jh0.set 0 (.longArray (arr0.set (UInt32.ofNat done.length).toNat (cellKeyOfModel c) h.2)), hp1)
            else none) = some (none, jh1, hp1)
          rw [dite_eq_left hcond]
          congr 1; congr 1; congr 1
          have hsetEq : arr0.set (UInt32.ofNat done.length).toNat (cellKeyOfModel c) hcond.2 =
              ((done ++ [c]).map cellKeyOfModel ++ List.replicate rest.length 0).toArray := by
            have := fb_list_set_append_replicate done c rest (by simp)
            simpa [arr0, hidxNat] using this
          change ({ objects := #[.longArray (arr0.set (UInt32.ofNat done.length).toNat (cellKeyOfModel c) hcond.2)], statics := jh0.statics } : Jvm.JvmHeap FlatBridgeExt) = jh1
          rw [hsetEq]
        change fbHooks.stepInvokeStatic
          ⟨56, [.i64 (cellKeyOfModel c), .i32 (UInt32.ofNat done.length), .heapRef 0], locs56, jh0, hp1⟩
          "kotlin/ULongArray" "set-k8EXiF4" "([JIJ)V" = Sum.inl (some ⟨57, [], locs56, jh1, hp1⟩)
        have hpop : popArgs (countDescArgs "([JIJ)V")
            ([.i64 (cellKeyOfModel c), .i32 (UInt32.ofNat done.length), .heapRef 0] : List FBVal) =
            some ([.heapRef 0, .i32 (UInt32.ofNat done.length), .i64 (cellKeyOfModel c)], []) := rfl
        unfold fbHooks mkSimpleHooks
        dsimp only
        rw [hpop]
        dsimp only
        rw [hinv]
      rw [show f + 4 = (f + 3) + 1 by omega, fb_runRes_nonbranch rfl rfl hset]
      rfl
    have hl3'' : locs56 3 = .heapRef 0 := by simp [locs56, locs42, Jvm.setLocal, hl3]
    have hl6'' : locs56 6 = .i32 (UInt32.ofNat (done ++ [c]).length) := by
      simp only [locs56, locs42, Jvm.setLocal, hidxSucc]; rfl
    have hl7'' : locs56 7 = .ext (.iterRef 0) := by simp [locs56, locs42, Jvm.setLocal, hl7]
    obtain ⟨locs', hpres', hih⟩ := ih (done ++ [c]) locs56 extra (by simp; omega) hl3'' hl6'' hl7''
    refine ⟨locs', fun i hi => ?_, ?_⟩
    · rw [hpres' i hi]
      have : i ≠ 6 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 12 ∧ i ≠ 13 := by omega
      simp [locs56, locs42, Jvm.setLocal, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
    · rw [show 27 * (rest.length + 1) + 3 + extra = (27 * rest.length + 3 + extra + 16 + 1) + 10 by omega]
      simp only [List.map_cons]
      rw [h32_42, h42_44, h44_32]
      simpa [jh1, hp1, List.append_assoc] using hih

/-- Universally quantified inductive equivalence for `buildQuadtreeBottomUp` over an arbitrary
list of live cells `cells` (`cells.length < 2147483647`), verifying array allocation, iterator
population with `cellKeyOf`, `f_Algorithm_cellsToMacroCell`, `IntOffset` corner packing, and
`internMacroCellDag`. -/
theorem flat_buildQuadtreeBottomUp_inductive_equiv
    (arId : Nat) (cells : List UInt64) (hlen : cells.length < 2147483647)
    (cellsFn : Array UInt64 → UInt64 × UInt64 × Nat)
    (dagFn : Nat → UInt64 → FlatBridgeExt → Option (UInt64 × UInt32)) :
    let keys := (cells.map cellKeyOfModel).toArray
    let res := cellsFn keys
    let cornerOff := packIntOffset (keyCoordinateModel res.1) (keyCoordinateModel res.2.1)
    let expected : FBVal :=
      match dagFn arId cornerOff (.macroCell res.2.2) with
      | some (outOff, rid) => .ext (.pairVal (.boxedOffset outOff) (.boxedUInt rid))
      | none => .null
    ∃ endSt,
      Jvm.runJvmRes fbHooks (27 * cells.length + 96) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
        (initFBState [(0, .ext (.cellState cells none)), (1, .ext (.arena arId))]
          { internDagFn := dagFn, cellsToMacroCellFn := cellsFn }) =
        some (expected, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.longArray keys) := by
  dsimp only
  let keys := (cells.map cellKeyOfModel).toArray
  let res := cellsFn keys
  let hp0 : FlatBridgeHeap := { internDagFn := dagFn, cellsToMacroCellFn := cellsFn }
  let st0 := initFBState [(0, .ext (.cellState cells none)), (1, .ext (.arena arId))] hp0
  have hlenNat : (UInt32.ofNat cells.length).toNat = cells.length := by
    change cells.length % 4294967296 = cells.length; omega
  have hneMax : (UInt32.ofNat cells.length == 2147483647) = false := by
    apply beq_false_of_ne; intro h
    have := congrArg UInt32.toNat h; rw [hlenNat] at this; change cells.length = 2147483647 at this; omega
  have ⟨hnotNeg, _⟩ := fb_u32_ofNat_nonneg cells.length hlen
  let locs32 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
    2 (.ext (.offsetSet cells none))) 3 (.heapRef 0)) 4 (.ext (.offsetSet cells none)))
    5 (.i32 0)) 6 (.i32 0)) 7 (.ext (.iterRef 0))
  let jh32 : Jvm.JvmHeap FlatBridgeExt := { objects := #[.longArray (Array.replicate cells.length 0)] }
  let hp32 : FlatBridgeHeap := {
    internDagFn := dagFn, cellsToMacroCellFn := cellsFn,
    iters := [(0, cells.map (fun p => .ext (.boxedOffset p)))], nextIterId := 1 }
  have h0_32 (f : Nat) :
      Jvm.runJvmRes fbHooks (f + 27) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog st0 =
      Jvm.runJvmRes fbHooks f FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
        ⟨32, [], locs32, jh32, hp32⟩ := by
    have h0_12 : Jvm.runJvmRes fbHooks (f + 27) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog st0 =
        Jvm.runJvmRes fbHooks (f + 15) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨12, [.i32 2147483647, .i32 (UInt32.ofNat cells.length)],
            Jvm.setLocal st0.locals 2 (.ext (.offsetSet cells none)), {}, hp0⟩ := rfl
    rw [h0_12]
    have h12_18 : Jvm.runJvmRes fbHooks (f + 15) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
        ⟨12, [.i32 2147483647, .i32 (UInt32.ofNat cells.length)],
          Jvm.setLocal st0.locals 2 (.ext (.offsetSet cells none)), {}, hp0⟩ =
        Jvm.runJvmRes fbHooks (f + 14) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨18, [], Jvm.setLocal st0.locals 2 (.ext (.offsetSet cells none)), {}, hp0⟩ :=
      runJvmRes_if_icmpne_branch fbHooks (f + 14) 18 _ _ _ _ [] rfl rfl hneMax
    rw [h12_18]
    have h18_20 : Jvm.runJvmRes fbHooks (f + 14) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
        ⟨18, [], Jvm.setLocal st0.locals 2 (.ext (.offsetSet cells none)), {}, hp0⟩ =
        Jvm.runJvmRes fbHooks (f + 12) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          ⟨20, [.i32 (UInt32.ofNat cells.length)], Jvm.setLocal st0.locals 2 (.ext (.offsetSet cells none)), {}, hp0⟩ := rfl
    rw [h18_20]
    have halloc : Jvm.stepInstr fbHooks (.invokestatic "kotlin/ULongArray" "constructor-impl" "(I)[J")
        ⟨20, [.i32 (UInt32.ofNat cells.length)], Jvm.setLocal st0.locals 2 (.ext (.offsetSet cells none)), {}, hp0⟩ =
        Sum.inl (some ⟨21, [.heapRef 0], Jvm.setLocal st0.locals 2 (.ext (.offsetSet cells none)), jh32, hp0⟩) := by
      change fbHooks.stepInvokeStatic
        ⟨20, [.i32 (UInt32.ofNat cells.length)], Jvm.setLocal st0.locals 2 (.ext (.offsetSet cells none)), {}, hp0⟩
        "kotlin/ULongArray" "constructor-impl" "(I)[J" = _
      unfold fbHooks
      exact mkSimpleHooks_stepInvokeStatic_some (args := [.i32 (UInt32.ofNat cells.length)]) (rest := []) rfl
        (by
          change (if (UInt32.ofNat cells.length).toBitVec.slt 0#32 then none
            else some (some (Jvm.JvmVal.heapRef 0),
              ({ objects := #[.longArray (Array.replicate (UInt32.ofNat cells.length).toNat 0)] } : Jvm.JvmHeap FlatBridgeExt),
              hp0)) = some (some (.heapRef 0), jh32, hp0)
          simp only [hnotNeg, Bool.false_eq_true, ↓reduceIte, hlenNat]; rfl)
    rw [show f + 12 = (f + 11) + 1 by omega, fb_runRes_nonbranch rfl rfl halloc]
    rfl
  obtain ⟨locs60, hpres60, hloop⟩ := fb_buildQuadtree_loop cellsFn dagFn cells [] locs32 66 (by simp [hlen])
    rfl rfl rfl
  simp only [List.map_nil, List.nil_append] at hloop
  have hl1 : locs60 1 = .ext (.arena arId) := by rw [hpres60 1 (by omega)]; rfl
  have hl3 : locs60 3 = .heapRef 0 := by rw [hpres60 3 (by omega)]; rfl
  let jh60 : Jvm.JvmHeap FlatBridgeExt := { objects := #[.longArray keys] }
  let hp60 : FlatBridgeHeap := { internDagFn := dagFn, cellsToMacroCellFn := cellsFn, iters := [(0, [])], nextIterId := 1 }
  have hwrap : locs60 = Jvm.setLocal (Jvm.setLocal locs60 1 (.ext (.arena arId))) 3 (.heapRef 0) := by
    funext i; unfold Jvm.setLocal; rcases i with _ | _ | _ | _ | n <;> simp_all
  let rawOff := UInt64.ofBitVec ((keyCoordinateModel res.1).toBitVec.signExtend 64) <<< 32 |||
    (UInt64.ofBitVec ((keyCoordinateModel res.2.1).toBitVec.signExtend 64) &&& 4294967295)
  have htail :
      ∃ endSt,
        Jvm.runJvmRes fbHooks 66 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog ⟨60, [], locs60, jh60, hp60⟩ =
          some ((match dagFn arId rawOff (.macroCell res.2.2) with
            | some (outOff, rid) => .ext (.pairVal (.boxedOffset outOff) (.boxedUInt rid))
            | none => .null), endSt) ∧
        endSt.jvmHeap.get? 0 = some (.longArray keys) := by
    rw [hwrap]; exact ⟨_, rfl, rfl⟩
  obtain ⟨endSt, hres, harr⟩ := htail
  have hoff : rawOff = packIntOffset (keyCoordinateModel res.1) (keyCoordinateModel res.2.1) := by
    dsimp only [rawOff]; unfold packIntOffset
    rw [i2l_shl32, i2l_and_low32, u32_toUInt64_and_low32]
  refine ⟨endSt, ?_, harr⟩
  rw [show 27 * cells.length + 96 = (27 * cells.length + 3 + 66) + 27 by omega]
  rw [h0_32]
  have hrep : (List.replicate cells.length (0 : UInt64)).toArray = Array.replicate cells.length 0 := by simp
  dsimp only [jh32]
  rw [← hrep, hloop, hres, hoff]

/-- Equivalence of `AllCellsIterator` primary and bridge constructors (`<init>` and `<init>_1`). -/
theorem flat_allCellsIterator_init_equiv (arId : Nat) (stk : FBVal) (exp : UInt64)
    (hstk : match stk with | .ext (.cursorStack _ _) | .heapRef _ | .null => true | _ => false) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance allIterCls [])
    (∃ endSt,
      Jvm.runJvmRes fbHooks 20 AllCellsIterator_init_prog
        (initFBState [(0, .heapRef addr), (1, .ext (.arena arId)), (2, stk), (3, .i64 exp)] {} jh) =
        some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap addr "arena" = some (.ext (.arena arId)) ∧
      fbGetField? endSt.jvmHeap addr "stack" = some stk ∧
      fbGetField? endSt.jvmHeap addr "expectedCount" = some (.boxedULong exp)) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 10 AllCellsIterator_init_1_prog
        (initFBState [(0, .heapRef addr), (1, .ext (.arena arId)), (2, stk), (3, .i64 exp)] {} jh) =
        some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap addr "arena" = some (.ext (.arena arId)) ∧
      fbGetField? endSt.jvmHeap addr "stack" = some stk ∧
      fbGetField? endSt.jvmHeap addr "expectedCount" = some (.boxedULong exp)) := by
  dsimp only
  refine ⟨?_, ⟨_, rfl, rfl, rfl, rfl⟩⟩
  cases stk with
  | ext e =>
    cases e <;> simp at hstk
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  | heapRef a => exact ⟨_, rfl, rfl, rfl, rfl⟩
  | null => exact ⟨_, rfl, rfl, rfl, rfl⟩
  | _ => simp at hstk

/-- Equivalence of `WindowCellsIterator` primary and bridge constructors (`<init>` and `<init>_1`). -/
theorem flat_windowCellsIterator_init_equiv (arId : Nat) (stk : FBVal) (l t r b : UInt32)
    (hstk : match stk with | .ext (.cursorStack _ _) | .heapRef _ | .null => true | _ => false) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance winIterCls [])
    (∃ endSt,
      Jvm.runJvmRes fbHooks 25 WindowCellsIterator_init_prog
        (initFBState [(0, .heapRef addr), (1, .ext (.arena arId)), (2, stk), (3, .ext (.intRect l t r b))] {} jh) =
        some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap addr "arena" = some (.ext (.arena arId)) ∧
      fbGetField? endSt.jvmHeap addr "stack" = some stk ∧
      fbGetField? endSt.jvmHeap addr "expectedCount" = some .null ∧
      fbGetField? endSt.jvmHeap addr "cellWindow" = some (.ext (.intRect l t r b))) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 10 WindowCellsIterator_init_1_prog
        (initFBState [(0, .heapRef addr), (1, .ext (.arena arId)), (2, stk), (3, .ext (.intRect l t r b))] {} jh) =
        some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap addr "arena" = some (.ext (.arena arId)) ∧
      fbGetField? endSt.jvmHeap addr "stack" = some stk ∧
      fbGetField? endSt.jvmHeap addr "expectedCount" = some .null ∧
      fbGetField? endSt.jvmHeap addr "cellWindow" = some (.ext (.intRect l t r b))) := by
  dsimp only
  refine ⟨?_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩⟩
  cases stk with
  | ext e =>
    cases e <;> simp at hstk
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  | heapRef a => exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  | null => exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  | _ => simp at hstk

/-- Equivalence of `AllCellsIterator.step()` on `Done` and arbitrary `CellFrame$Leaf` frames
(verifying exact `Int.MIN_VALUE..Int.MAX_VALUE+1` bounds passed to `f_Algorithm_leafRowMask` and
field updates `mask`, `x0`, `y0`, `stack`). -/
theorem flat_allCellsIterator_step_done_and_leaf_equiv (arId : Nat) (bits x0 y0 : UInt64)
    (maskFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt64) :
    let jhDone : Jvm.JvmHeap FlatBridgeExt := { objects := #[
      .objArray "java/lang/Object" #[.boxedInt 0],
      .instance allIterCls [("arena", .ext (.arena arId)), ("stack", .heapRef 0),
        ("mask", .i64 9), ("x0", .i64 1), ("y0", .i64 2)]
    ] }
    let jhLeaf : Jvm.JvmHeap FlatBridgeExt := { objects := #[
      .objArray "java/lang/Object" #[.boxedInt 0],
      .objArray "java/lang/Object" #[.boxedInt 1, .ext (.leafFrame bits x0 y0), .heapRef 0],
      .instance allIterCls [("arena", .ext (.arena arId)), ("stack", .heapRef 1),
        ("mask", .i64 0), ("x0", .i64 0), ("y0", .i64 0)]
    ] }
    let m := maskFn bits x0 y0 18446744071562067968 18446744071562067968 2147483648 2147483648 0
    (∃ endSt,
      Jvm.runJvmRes fbHooks 60 AllCellsIterator_step_prog
        (initFBState [(0, .heapRef 1)] { leafRowMaskFn := maskFn } jhDone) = some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap 1 "mask" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 1 "x0" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 1 "y0" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 1 "stack" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 120 AllCellsIterator_step_prog
        (initFBState [(0, .heapRef 2)] { leafRowMaskFn := maskFn } jhLeaf) = some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap 2 "mask" = some (.i64 m) ∧
      fbGetField? endSt.jvmHeap 2 "x0" = some (.i64 x0) ∧
      fbGetField? endSt.jvmHeap 2 "y0" = some (.i64 y0) ∧
      fbGetField? endSt.jvmHeap 2 "stack" = some (.heapRef 0)) := by
  intro jhDone jhLeaf m
  refine ⟨?_, ?_⟩
  · have hfast : ∃ endSt, Jvm.runJvmResFast fbHooks 60 AllCellsIterator_step_prog 0 AllCellsIterator_step_prog
        (initFBState [(0, .heapRef 1)] { leafRowMaskFn := maskFn } jhDone) = some (.unit, endSt) ∧
        fbGetField? endSt.jvmHeap 1 "mask" = some (.i64 0) ∧
        fbGetField? endSt.jvmHeap 1 "x0" = some (.i64 0) ∧
        fbGetField? endSt.jvmHeap 1 "y0" = some (.i64 0) ∧
        fbGetField? endSt.jvmHeap 1 "stack" = some (.heapRef 0) := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨endSt, hf, hm, hx, hy, hs⟩ := hfast
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 fbHooks _ _ _ _ rfl hf, hm, hx, hy, hs⟩
  · let jhLeafEnd : Jvm.JvmHeap FlatBridgeExt := { objects := #[
      .objArray "java/lang/Object" #[.boxedInt 0],
      .objArray "java/lang/Object" #[.boxedInt 1, .ext (.leafFrame bits x0 y0), .heapRef 0],
      .instance allIterCls [("stack", .heapRef 0), ("y0", .i64 y0), ("x0", .i64 x0),
        ("mask", .i64 m), ("arena", .ext (.arena arId))]
    ] }
    have hfast : ∃ locsEnd, Jvm.runJvmResFast fbHooks 120 AllCellsIterator_step_prog 0 AllCellsIterator_step_prog
        (initFBState [(0, .heapRef 2)] { leafRowMaskFn := maskFn } jhLeaf) =
        some (.unit, ⟨910, [], locsEnd, jhLeafEnd, { leafRowMaskFn := maskFn }⟩) := ⟨_, rfl⟩
    obtain ⟨locsEnd, hf⟩ := hfast
    exact ⟨⟨910, [], locsEnd, jhLeafEnd, { leafRowMaskFn := maskFn }⟩,
      Jvm.runJvmRes_of_runJvmResFast0 fbHooks _ _ _ _ rfl hf, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
/-- Equivalence of `WindowCellsIterator.step()` on `Done` and arbitrary `CellFrame$Leaf` frames
with arbitrary `IntRect(l, t, r, b)` bounds (verifying exact sign-extended `Int.toLong` window
coordinates passed to `f_Algorithm_leafRowMask` and `mask`/`x0`/`y0`/`stack` field updates). -/
theorem flat_windowCellsIterator_step_done_and_leaf_equiv (arId : Nat) (bits x0 y0 : UInt64)
    (l t r b : UInt32)
    (maskFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt64) :
    let jhDone : Jvm.JvmHeap FlatBridgeExt := { objects := #[
      .objArray "java/lang/Object" #[.boxedInt 0],
      .instance winIterCls [("arena", .ext (.arena arId)), ("cellWindow", .ext (.intRect l t r b)),
        ("stack", .heapRef 0), ("mask", .i64 9), ("x0", .i64 1), ("y0", .i64 2)]
    ] }
    let jhLeaf : Jvm.JvmHeap FlatBridgeExt := { objects := #[
      .objArray "java/lang/Object" #[.boxedInt 0],
      .objArray "java/lang/Object" #[.boxedInt 1, .ext (.leafFrame bits x0 y0), .heapRef 0],
      .instance winIterCls [("arena", .ext (.arena arId)), ("cellWindow", .ext (.intRect l t r b)),
        ("stack", .heapRef 1), ("mask", .i64 0), ("x0", .i64 0), ("y0", .i64 0)]
    ] }
    let l64 := UInt64.ofBitVec (l.toBitVec.signExtend 64)
    let t64 := UInt64.ofBitVec (t.toBitVec.signExtend 64)
    let r64 := UInt64.ofBitVec (r.toBitVec.signExtend 64)
    let b64 := UInt64.ofBitVec (b.toBitVec.signExtend 64)
    let m := maskFn bits x0 y0 l64 t64 r64 b64 0
    (∃ endSt,
      Jvm.runJvmRes fbHooks 80 WindowCellsIterator_step_prog
        (initFBState [(0, .heapRef 1)] { leafRowMaskFn := maskFn } jhDone) = some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap 1 "mask" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 1 "x0" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 1 "y0" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 1 "stack" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 140 WindowCellsIterator_step_prog
        (initFBState [(0, .heapRef 2)] { leafRowMaskFn := maskFn } jhLeaf) = some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap 2 "mask" = some (.i64 m) ∧
      fbGetField? endSt.jvmHeap 2 "x0" = some (.i64 x0) ∧
      fbGetField? endSt.jvmHeap 2 "y0" = some (.i64 y0) ∧
      fbGetField? endSt.jvmHeap 2 "stack" = some (.heapRef 0)) := by
  intro jhDone jhLeaf l64 t64 r64 b64 m
  refine ⟨?_, ?_⟩
  · have hfast : ∃ endSt, Jvm.runJvmResFast fbHooks 80 WindowCellsIterator_step_prog 0 WindowCellsIterator_step_prog
        (initFBState [(0, .heapRef 1)] { leafRowMaskFn := maskFn } jhDone) = some (.unit, endSt) ∧
        fbGetField? endSt.jvmHeap 1 "mask" = some (.i64 0) ∧
        fbGetField? endSt.jvmHeap 1 "x0" = some (.i64 0) ∧
        fbGetField? endSt.jvmHeap 1 "y0" = some (.i64 0) ∧
        fbGetField? endSt.jvmHeap 1 "stack" = some (.heapRef 0) := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨endSt, hf, hm, hx, hy, hs⟩ := hfast
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 fbHooks _ _ _ _ rfl hf, hm, hx, hy, hs⟩
  · let jhLeafEnd : Jvm.JvmHeap FlatBridgeExt := { objects := #[
      .objArray "java/lang/Object" #[.boxedInt 0],
      .objArray "java/lang/Object" #[.boxedInt 1, .ext (.leafFrame bits x0 y0), .heapRef 0],
      .instance winIterCls [("stack", .heapRef 0), ("y0", .i64 y0), ("x0", .i64 x0),
        ("mask", .i64 m), ("arena", .ext (.arena arId)), ("cellWindow", .ext (.intRect l t r b))]
    ] }
    have hfast : ∃ locsEnd, Jvm.runJvmResFast fbHooks 140 WindowCellsIterator_step_prog 0 WindowCellsIterator_step_prog
        (initFBState [(0, .heapRef 2)] { leafRowMaskFn := maskFn } jhLeaf) =
        some (.unit, ⟨939, [], locsEnd, jhLeafEnd, { leafRowMaskFn := maskFn }⟩) := ⟨_, rfl⟩
    obtain ⟨locsEnd, hf⟩ := hfast
    exact ⟨⟨939, [], locsEnd, jhLeafEnd, { leafRowMaskFn := maskFn }⟩,
      Jvm.runJvmRes_of_runJvmResFast0 fbHooks _ _ _ _ rfl hf, rfl, rfl, rfl, rfl⟩

/-- Minimal heap for testing level-5 `CellFrame$Node` expansion in `AllCellsIterator` or `WindowCellsIterator`. -/
def fbIterNodeHeap (cls : String) (extraFields : List (String × FBVal))
    (nwId neId swId seId : UInt32) : Jvm.JvmHeap FlatBridgeExt :=
  { objects := #[
      .instance arenaCls [
        ("cellCount", .i32 1), ("cellLevel", .heapRef 1), ("cellPop", .heapRef 2),
        ("cellNw", .heapRef 3), ("cellNe", .heapRef 4), ("cellSw", .heapRef 5), ("cellSe", .heapRef 6)
      ],
      .byteArray #[5], .longArray #[1],
      .intArray #[nwId], .intArray #[neId], .intArray #[swId], .intArray #[seId],
      .objArray "java/lang/Object" #[.boxedInt 0],
      .instance cellFrameNodeCls [("id", .i32 0), ("x0", .i64 0), ("y0", .i64 0), ("fuel", .i32 4)],
      .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 8, .heapRef 7],
      .instance cls ([("arena", .heapRef 0)] ++ extraFields ++
        [("stack", .heapRef 9), ("mask", .i64 0), ("x0", .i64 0), ("y0", .i64 0)])
    ] }

/-- Minimal heap for testing `CellFrame$L4` expansion in `AllCellsIterator` or `WindowCellsIterator`. -/
def fbIterL4Heap (cls : String) (extraFields : List (String × FBVal)) : Jvm.JvmHeap FlatBridgeExt :=
  { objects := #[
      .instance arenaCls [
        ("l4Count", .i32 2), ("l4Nw", .heapRef 1), ("l4Ne", .heapRef 2), ("l4Sw", .heapRef 3), ("l4Se", .heapRef 4)
      ],
      .longArray #[0, 1], .longArray #[0, 2], .longArray #[0, 4], .longArray #[0, 8],
      .objArray "java/lang/Object" #[.boxedInt 0],
      .instance cellFrameL4Cls [("id", .i32 1), ("x0", .i64 0), ("y0", .i64 0)],
      .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 6, .heapRef 5],
      .instance cls ([("arena", .heapRef 0)] ++ extraFields ++
        [("stack", .heapRef 7), ("mask", .i64 0), ("x0", .i64 0), ("y0", .i64 0)])
    ] }


end Algorithm.KotlinJvmVerification

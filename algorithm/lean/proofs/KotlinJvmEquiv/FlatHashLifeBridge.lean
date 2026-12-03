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
  deriving DecidableEq, Repr, Inhabited

/-- Auxiliary heap state for `FlatHashLifeCellState.kt` proofs. -/
structure FlatBridgeHeap where
  l4Count : UInt32 := 0
  cellCount : UInt32 := 0
  remapL4Size : UInt32 := 256
  remapCellSize : UInt32 := 256
  overflow : UInt32 := 0
  rootFits : Bool := true
  emitsPastX : Bool := false
  emitsPastY : Bool := false
  containsCellRes : Bool := false
  importNeedsChildrenRes : Bool := false
  importNodeRes : UInt32 := 7
  importLevel4Res : UInt32 × UInt32 × UInt32 := (0, 0, 7)
  memoGetRes : Option UInt32 := none
  internRes : UInt32 := 7
  leafChunkKeyFn : UInt64 → UInt64 → UInt32 → UInt64 := fun _ _ _ => 0
  cellPop : Array UInt64 := #[42]
  cellsToMacroCellFn : Array UInt64 → UInt64 × UInt64 × Nat := fun _ => (flatKeyBias, flatKeyBias, 0)
  withCellFn : UInt64 → Bool → List UInt64 := fun cell alive => if alive then [cell] else []
  cursorSteps : List (UInt64 × UInt64 × UInt64 × Bool) := []
  iters : List (Nat × List (Jvm.JvmVal FlatBridgeExt)) := []
  nextIterId : Nat := 0
  hashSets : List (Nat × List UInt64) := []
  nextHashSetId : Nat := 0
  nextResult : UInt64 := 0
  initEmptyCalled : Bool := false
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
private def idKeyCls : String := "com/alexvanyo/composelife/model/IdentityKey"
private def arenaCls : String := "com/alexvanyo/composelife/algorithm/FlatHashLifeArena"
private def hlStateCls : String := "com/alexvanyo/composelife/model/HashLifeCellState"
private def arenaExCls : String := "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException"

private def fbIsSubtype (sub sup : String) : Bool :=
  bridgeStdIsSubtypeOf sub sup ||
  (sub == flatStateCls && sup == "com/alexvanyo/composelife/model/CellState") ||
  (sub == hlStateCls && sup == "com/alexvanyo/composelife/model/CellState") ||
  (sub == flatAliveCls && (sup == "java/util/Set" || sup == "java/lang/Iterable" || sup == "java/util/Collection")) ||
  (sub == flatWinCls && sup == "java/lang/Iterable") ||
  (sub == "java/util/LinkedHashMap" && sup == "java/util/Map") ||
  (sub == "java/util/HashSet" && (sup == "java/util/Set" || sup == "java/util/Collection" || sup == "java/lang/Iterable"))

private def fbGetField? (jh : Jvm.JvmHeap FlatBridgeExt) (addr : Nat) (field : String) : Option FBVal :=
  match jh.get? addr with
  | some (.instance _ fields) => (fields.find? (fun (f, _) => f == field)).map Prod.snd
  | _ => none

private def isInstanceOfCls (jh : Jvm.JvmHeap FlatBridgeExt) (cls : String) (addr : Nat) : Bool :=
  match jh.get? addr with
  | some (.instance objCls _) => objCls == cls || fbIsSubtype objCls cls
  | _ => false

private def isArenaVal (jh : Jvm.JvmHeap FlatBridgeExt) : FBVal → Bool
  | .ext (.arena _) => true
  | .heapRef addr => isInstanceOfCls jh arenaCls addr
  | _ => false

private def isMacroCellVal : FBVal → Bool
  | .ext (.macroCell _) | .ext (.level4 _ _ _ _) | .ext (.cellNode _ _ _ _ _) => true
  | _ => false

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
      [ar, .ext (.cursorStack _ _)]
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "access$emitsAnyCellPastX", _,
      [ar, .ext (.cursorStack _ _)] =>
    if isArenaVal st.jvmHeap ar then
      some (some (.i32 (if st.heap.emitsPastX then 1 else 0)), st.jvmHeap, st.heap)
    else none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "emitsAnyCellPastY", _,
      [ar, .ext (.cursorStack _ _)]
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "access$emitsAnyCellPastY", _,
      [ar, .ext (.cursorStack _ _)] =>
    if isArenaVal st.jvmHeap ar then
      some (some (.i32 (if st.heap.emitsPastY then 1 else 0)), st.jvmHeap, st.heap)
    else none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "internMacroCellDag", _,
      [.heapRef hlAddr, ar] =>
    if isInstanceOfCls st.jvmHeap hlStateCls hlAddr && isArenaVal st.jvmHeap ar then
      match fbGetField? st.jvmHeap hlAddr "offset" with
      | some (.i64 off) =>
        some (some (.ext (.pairVal (.boxedOffset off) (.boxedUInt st.heap.internRes))), st.jvmHeap, st.heap)
      | _ => none
    else none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "internMacroCellDag$intern", _,
      [.heapRef mapAddr, ar, mc] =>
    if isInstanceOfCls st.jvmHeap "java/util/Map" mapAddr && isArenaVal st.jvmHeap ar && isMacroCellVal mc then
      some (some (.i32 st.heap.internRes), st.jvmHeap, st.heap)
    else none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt", "f_Algorithm_cellsToMacroCell-QwZRm1k", _,
      [.heapRef arrAddr] =>
    match st.jvmHeap.get? arrAddr with
    | some (.longArray keys) =>
      let res := st.heap.cellsToMacroCellFn keys
      some (some (.ext (.pairVal (.boxedULong res.1) (.pairVal (.boxedULong res.2.1) (.macroCell res.2.2)))),
        st.jvmHeap, st.heap)
    | _ => none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt", "f_Algorithm_importNeedsChildren", _, [mc] =>
    if isMacroCellVal mc then
      some (some (.i32 (if st.heap.importNeedsChildrenRes then 1 else 0)), st.jvmHeap, st.heap)
    else none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt", "f_Algorithm_cellCursorDone", _,
      [.ext (.cursorStack d _)] =>
    some (some (.i32 (if d then 1 else 0)), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt", "f_Algorithm_leafChunkKey-jXDDuk8", "(JJI)J",
      [.i64 x0, .i64 y0, .i32 k] =>
    some (some (.i64 (st.heap.leafChunkKeyFn x0 y0 k)), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/HashLifeCellStateKt", "toHashLifeCellState", _, [.heapRef addr] =>
    if isInstanceOfCls st.jvmHeap "com/alexvanyo/composelife/model/CellState" addr then
      let off := match fbGetField? st.jvmHeap addr "offset" with
        | some (.i64 o) => o
        | _ => 0
      some (some (.ext (.hashLifeState off (.macroCell 0))), st.jvmHeap, st.heap)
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

def fbHooks : Jvm.JvmHooks FlatBridgeExt FlatBridgeHeap :=
  mkSimpleHooks
    (isSubtypeOf := fbIsSubtype)
    (instanceOfExt := fun e cls =>
      match e, cls with
      | .level4 _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$Level4Node" => true
      | _, _ => false)
    (checkCastExt := fun cls e =>
      match e, cls with
      | .level4 _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$Level4Node"
      | .level4 _ _ _ _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
      | .cellNode _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$CellNode"
      | .cellNode _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
      | .macroCell _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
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
    (beqRefExt := fun a b => some (a == b))
    (invokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "initEmptyNodes", [ar] =>
        if isArenaVal st.jvmHeap ar then
          some (none, st.jvmHeap, { st.heap with initEmptyCalled := true })
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getL4Count-pVg5ArA", [ar] =>
        if isArenaVal st.jvmHeap ar then
          some (some (.i32 st.heap.l4Count), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellCount-pVg5ArA", [ar] =>
        if isArenaVal st.jvmHeap ar then
          some (some (.i32 st.heap.cellCount), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getRemapL4--hP7Qyg", [ar] =>
        if isArenaVal st.jvmHeap ar then
          let (arrAddr, jh') := st.jvmHeap.alloc (.intArray (Array.replicate st.heap.remapL4Size.toNat 0))
          some (some (.heapRef arrAddr), jh', st.heap)
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "setRemapL4--ajY-9A", [ar, .heapRef arrAddr] =>
        if isArenaVal st.jvmHeap ar then
          match st.jvmHeap.get? arrAddr with
          | some (.intArray arr) => some (none, st.jvmHeap, { st.heap with remapL4Size := UInt32.ofNat arr.size })
          | _ => none
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getRemapCell--hP7Qyg", [ar] =>
        if isArenaVal st.jvmHeap ar then
          let (arrAddr, jh') := st.jvmHeap.alloc (.intArray (Array.replicate st.heap.remapCellSize.toNat 0))
          some (some (.heapRef arrAddr), jh', st.heap)
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "setRemapCell--ajY-9A", [ar, .heapRef arrAddr] =>
        if isArenaVal st.jvmHeap ar then
          match st.jvmHeap.get? arrAddr with
          | some (.intArray arr) => some (none, st.jvmHeap, { st.heap with remapCellSize := UInt32.ofNat arr.size })
          | _ => none
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellPop-Y2RjT0g", [ar] =>
        if isArenaVal st.jvmHeap ar then
          some (some (.ext (.cellPopArr st.heap.cellPop)), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getOverflow-w2LRezQ", [ar] =>
        if isArenaVal st.jvmHeap ar then
          some (some (.i32 st.heap.overflow), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "rootFitsInIntRange-OzbTU-A",
          [ar, .i32 _, .i32 _, .i32 _] =>
        if isArenaVal st.jvmHeap ar then
          some (some (.i32 (if st.heap.rootFits then 1 else 0)), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellCursorStart-OzbTU-A",
          [ar, .i32 _, .i32 _, .i32 _] =>
        if isArenaVal st.jvmHeap ar then
          some (some (.ext (.cursorStack false 0)), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "containsCell-OzbTU-A",
          [ar, .i32 _, .i64 _, .i64 _] =>
        if isArenaVal st.jvmHeap ar then
          some (some (.i32 (if st.heap.containsCellRes then 1 else 0)), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "importLevel4Root-ULHMgLU",
          [ar, .i32 _, .i32 _, .i64 _, .i64 _, .i64 _, .i64 _] =>
        if isArenaVal st.jvmHeap ar then
          let (x, y, rid) := st.heap.importLevel4Res
          some (some (.ext (.pairVal (.boxedInt x) (.pairVal (.boxedInt y) (.boxedUInt rid)))), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "importMacroCellNode-9bvu2Wk",
          [ar, mc, .i32 _, .i32 _, .i32 _, .i32 _] =>
        if isArenaVal st.jvmHeap ar && isMacroCellVal mc then
          some (some (.i32 st.heap.importNodeRes), st.jvmHeap, st.heap)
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
          some (some (.i32 (if fitsInIntRangeModel st.heap.rootFits st.heap.emitsPastX st.heap.emitsPastY then 1 else 0)),
            st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getMacroCell", [.ext (.hashLifeState _ mc)] =>
        some (some (.ext mc), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getOffset-nOcc-ac", [.ext (.hashLifeState off _)] =>
        some (some (.i64 off), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "withCell-ar5cAso",
          [.ext (.hashLifeState _ _), .i64 cell, .i32 alive] =>
        some (some (.ext (.cellState (st.heap.withCellFn cell (alive != 0)) none)), st.jvmHeap, st.heap)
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
        if isInstanceOfCls st.jvmHeap cursorCls addr then
          match fbGetField? st.jvmHeap addr "mask" with
          | some (.i64 m) => some (some (.i32 (if m != 0 then 1 else 0)), st.jvmHeap, st.heap)
          | _ => none
        else none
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
      | "java/lang/Number", "intValue", [.ext (.boxedInt v)] =>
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
          let v : FBVal := match st.heap.memoGetRes with | some id => .ext (.boxedUInt id) | none => .null
          some (some v, st.jvmHeap, st.heap)
        else none
      | "java/util/Map", "put", [.heapRef mapAddr, .heapRef keyAddr, val] =>
        if isInstanceOfCls st.jvmHeap "java/util/Map" mapAddr && isInstanceOfCls st.jvmHeap idKeyCls keyAddr then
          match val with
          | .boxedUInt _ | .ext (.boxedUInt _) => some (some .null, st.jvmHeap, st.heap)
          | _ => none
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
           .i32 _, .i32 _,
           .heapRef cellNw, .heapRef cellNe, .heapRef cellSw, .heapRef cellSe,
           .heapRef cellLevel, .heapRef cellPop,
           .heapRef cellStepRes, .heapRef cellBuckets, .heapRef cellNext,
           .i32 _, .i32 _,
           .heapRef remapL4, .heapRef remapCell,
           .i32 _, .null] =>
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
          let jh' := st.jvmHeap.set addr (.instance arenaCls [])
          some (none, jh', st.heap)
        else none
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "<init>",
          [.heapRef addr, .i64 off, .i32 rid, ar, .null] =>
        if isInstanceOfCls st.jvmHeap flatStateCls addr && isArenaVal st.jvmHeap ar then
          let jh' := st.jvmHeap.set addr
            (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", ar)])
          some (none, jh', st.heap)
        else none
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "<init>",
          [.heapRef addr, .i64 off, .i32 rid, ar] =>
        if isInstanceOfCls st.jvmHeap flatStateCls addr && isArenaVal st.jvmHeap ar then
          let jh' := st.jvmHeap.set addr
            (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", ar)])
          some (none, jh', st.heap)
        else none
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "containsOffset--gyyYBs",
          [.heapRef addr, .i64 _] =>
        if isInstanceOfCls st.jvmHeap flatStateCls addr then
          some (some (.i32 (if st.heap.containsCellRes then 1 else 0)), st.jvmHeap, st.heap)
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
      | "com/alexvanyo/composelife/model/CellCursorIterator", "<init>", [.heapRef addr, stk, exp] =>
        let stkOk := match stk with | .ext (.cursorStack _ _) | .null => true | _ => false
        let expOk := match exp with | .null | .boxedULong _ | .ext (.boxedULong _) => true | _ => false
        if isInstanceOfCls st.jvmHeap cursorCls addr && stkOk && expOk then
          let jh' := st.jvmHeap.set addr (.instance cursorCls [("stack", stk), ("expectedCount", exp)])
          some (none, jh', st.heap)
        else none
      | "java/lang/UnsupportedOperationException", "<init>",
          [.allocRef "java/lang/UnsupportedOperationException",
           .allocRef "java/lang/UnsupportedOperationException", .str _] =>
        some (some (.allocRef "java/lang/UnsupportedOperationException"), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/IdentityKey", "<init>", [.heapRef addr, node] =>
        if isInstanceOfCls st.jvmHeap idKeyCls addr && isMacroCellVal node then
          let jh' := st.jvmHeap.set addr (.instance idKeyCls [("node", node)])
          some (none, jh', st.heap)
        else none
      | "java/util/LinkedHashMap", "<init>", [.heapRef addr] =>
        if isInstanceOfCls st.jvmHeap "java/util/LinkedHashMap" addr then
          let jh' := st.jvmHeap.set addr (.instance "java/util/LinkedHashMap" [])
          some (none, jh', st.heap)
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
    (formatConcatArgExt := fun _ _ v =>
      match v with
      | .ext (.offsetSet cells _) => some (formatOffsetSet cells)
      | _ => none)

private theorem fb_runRes_nonbranch {fuel : Nat} {prog : List Jvm.JvmInstr} {st st' : FBState}
    {instr : Jvm.JvmInstr} (hget : prog[st.pc]? = some instr) (hnbr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr fbHooks instr st = Sum.inl (some st')) :
    Jvm.runJvmRes fbHooks (fuel + 1) prog st = Jvm.runJvmRes fbHooks fuel prog st' := by
  rw [Jvm.runJvmRes_nonbranch fbHooks fuel prog st instr hget hnbr, hstep]

private theorem fb_run_nonbranch {fuel : Nat} {prog : List Jvm.JvmInstr} {st st' : FBState}
    {instr : Jvm.JvmInstr} (hget : prog[st.pc]? = some instr) (hnbr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr fbHooks instr st = Sum.inl (some st')) :
    Jvm.runJvm fbHooks (fuel + 1) prog st = Jvm.runJvm fbHooks fuel prog st' := by
  rw [Jvm.runJvm_nonbranch fbHooks fuel prog st instr hget hnbr, hstep]

private theorem fb_step_aload {pc slot : Nat} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} {v : FBVal} (hv : locs slot = v) :
    Jvm.stepInstr fbHooks (.aload slot) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
  cases hv; rfl

private theorem fb_step_iload {pc slot : Nat} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} {v : FBVal} (hv : locs slot = v) :
    Jvm.stepInstr fbHooks (.iload slot) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
  cases hv; rfl

private theorem fb_step_lload {pc slot : Nat} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} {v : FBVal} (hv : locs slot = v) :
    Jvm.stepInstr fbHooks (.lload slot) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
  cases hv; rfl

private theorem fb_iteZero (v : FBVal) (t e : Option FBVal) :
    fbHooks.iteZero? v t e =
      match fbHooks.isZero? v with | some true => t | some false => e | none => none := by
  change (match v.asI32? with | some iv => Jvm.defaultIteVal (iv == 0) t e | none => none) =
    match v.asI32?.map (· == 0) with | some true => t | some false => e | none => none
  cases v.asI32? with
  | none => rfl
  | some iv => dsimp only [Option.map]; rw [Jvm.defaultIteVal_eq_if]; cases (iv == 0) <;> rfl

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
    Sum.inl (some ⟨pc + 1, stk, ls, jh, { hp with remapL4Size := UInt32.ofNat arr.size }⟩) := by
  change fbHooks.stepInvokeVirtual ⟨pc, .heapRef addr :: .ext (.arena arId) :: stk, ls, jh, hp⟩
    "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "setRemapL4--ajY-9A" "([I)V" = _
  unfold fbHooks
  apply mkSimpleHooks_stepInvokeVirtual_void (args := [.ext (.arena arId), .heapRef addr]) (rest := stk)
  · rfl
  · change (match jh.get? addr with
      | some (.intArray a) => some (none, jh, { hp with remapL4Size := UInt32.ofNat a.size })
      | _ => none) = _
    rw [hget]

private theorem fb_step_setRemapCell {pc addr arId : Nat} {arr : Array UInt32} {stk : List FBVal}
    {ls : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hget : jh.get? addr = some (.intArray arr)) :
    Jvm.stepInstr fbHooks
      (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "setRemapCell--ajY-9A" "([I)V")
      ⟨pc, .heapRef addr :: .ext (.arena arId) :: stk, ls, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, stk, ls, jh, { hp with remapCellSize := UInt32.ofNat arr.size }⟩) := by
  change fbHooks.stepInvokeVirtual ⟨pc, .heapRef addr :: .ext (.arena arId) :: stk, ls, jh, hp⟩
    "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "setRemapCell--ajY-9A" "([I)V" = _
  unfold fbHooks
  apply mkSimpleHooks_stepInvokeVirtual_void (args := [.ext (.arena arId), .heapRef addr]) (rest := stk)
  · rfl
  · change (match jh.get? addr with
      | some (.intArray a) => some (none, jh, { hp with remapCellSize := UInt32.ofNat a.size })
      | _ => none) = _
    rw [hget]

private theorem mkSimpleHooks_stepInvokeSpecial_void {Ext Heap : Type}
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
    (hcall : invokeSpecial st cls method desc args = some (none, jh', hp')) :
    (mkSimpleHooks isSubtypeOf instanceOfExt checkCastExt beqRefExt resolveStatic
      invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt).stepInvokeSpecial
        st cls method desc =
      Sum.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' }) := by
  dsimp only [mkSimpleHooks]
  rw [hpop]
  dsimp only
  rw [hcall]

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

private theorem fb_step_initEmptyNodes {pc addr : Nat} {stk : List FBVal}
    {ls : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hget : jh.get? addr = some (.instance arenaCls [])) :
    Jvm.stepInstr fbHooks
      (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "initEmptyNodes" "()V")
      ⟨pc, .heapRef addr :: stk, ls, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, stk, ls, jh, { hp with initEmptyCalled := true }⟩) := by
  change fbHooks.stepInvokeVirtual ⟨pc, .heapRef addr :: stk, ls, jh, hp⟩
    "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "initEmptyNodes" "()V" = _
  unfold fbHooks
  apply mkSimpleHooks_stepInvokeVirtual_void (args := [.heapRef addr]) (rest := stk)
  · rfl
  · change (if isArenaVal jh (.heapRef addr) then some (none, jh, { hp with initEmptyCalled := true }) else none) = _
    simp [isArenaVal, isInstanceOfCls, hget]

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
    ∃ endSt,
      Jvm.runJvmResFast fbHooks (extra + 124) FlatHashLifeCellStateKt_createFlatArena_prog
        323 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 323)
        ⟨323, stk323, ls, jh323, {}⟩ = some (.heapRef 19, endSt) ∧
      endSt.heap.initEmptyCalled = true := by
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
  let jh377 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := jh323.objects.push (.instance arenaCls []) }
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
      Sum.inl (some ⟨378, [.heapRef 19], ls350, jh377.set 19 (.instance arenaCls []), {}⟩) := by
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
         jh377.set 19 (.instance arenaCls []), { initEmptyCalled := true }⟩) := by
    conv => lhs; arg 5; whnf
    rw [fb_fast_step rfl (by simp) hInitStep]
    rw [fb_fast_step rfl (by simp) rfl]
    dsimp only
    rw [fb_fast_aload (v := .heapRef 19) (by simp [Jvm.setLocal])]
    rw [fb_fast_step rfl (by simp) (fb_step_initEmptyNodes (pc := 380) (addr := 19) (hget := rfl))]
    rw [fb_fast_aload (v := .heapRef 19) (by simp [Jvm.setLocal])]
    rfl
  exact ⟨_, h1.trans (h2.trans h3), rfl⟩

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
    ∃ endSt,
      Jvm.runJvmResFast fbHooks (156 + extra) FlatHashLifeCellStateKt_createFlatArena_prog
        291 (FlatHashLifeCellStateKt_createFlatArena_prog.drop 291)
        ⟨291, [], ls, jh291, {}⟩ = some (.heapRef 19, endSt) ∧
      endSt.heap.initEmptyCalled = true := by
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
  obtain ⟨endSt, hfin323, hinit323⟩ :=
    fb_createFlatArena_tail (UInt32.ofNat capNat - 1) l0 l1 l2 l3 l4 l13
      b5 b12 a6 a7 a8 a9 a10 a11 a14 a15 a16
      (Array.replicate remapL4Nat 0) (Array.replicate (capNat + 256) 0) ls313 extra
  refine ⟨endSt, ?_, hinit323⟩
  rw [Nat.add_comm 156 extra]
  refine h291_313.trans (h313_318.trans ?_)
  conv => lhs; arg 5; whnf
  rw [fb_fast_step rfl (by simp) (hUIntAlloc _ remapL4Nat hremapL4Lt _ _ _)]
  refine h319_322.trans ?_
  conv => lhs; arg 5; whnf
  rw [fb_fast_step rfl (by simp) (hUIntAlloc _ (capNat + 256) hremapCellLt _ _ _)]
  exact hfin323

theorem flat_createFlatArena_equiv_extra (pow : UInt32) (hpow : pow.toNat < 30) (extra : Nat) :
    let cap : Nat := 2 ^ pow.toNat
    ∃ addr endSt,
      Jvm.runJvmRes fbHooks (5 * (21 * cap + 3) + 342 + extra) FlatHashLifeCellStateKt_createFlatArena_prog
        (initFBState [(0, .i32 pow)]) = some (.heapRef addr, endSt) ∧
      endSt.heap.initEmptyCalled = true := by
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
  obtain ⟨endSt, hfin, hinit⟩ := fb_cfa_291_fin capNat hcapLt zeroL zeroL zeroL zeroL zeroL zeroL zeroB zeroB arr6 arr7 zeroI zeroI zeroI zeroI arr14 arr15 arr16 locs291 extra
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
  refine ⟨19, endSt, ?_, hinit⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 fbHooks _ _ _ _ rfl
  rw [show 5 * (21 * capNat + 3) + 342 + extra =
        (21 * capNat + 3 + ((21 * capNat + 3 + ((21 * capNat + 3 +
          ((21 * capNat + 3 + ((21 * capNat + 3 + (156 + extra)) + 44)) + 42)) + 46)) + 22)) + 32 by omega]
  exact (fb_cfa_0_32 pow hpow _).trans ((hloop1 _).trans ((h53_75 _).trans ((hloop2 _).trans
    ((h96_142 _).trans ((hloop3 _).trans ((h163_205 _).trans ((hloop4 _).trans
    ((h226_270 _).trans ((hloop5 _).trans hfin)))))))))

theorem flat_createFlatArena_equiv (pow : UInt32) (hpow : pow.toNat < 30) :
    let cap : Nat := 2 ^ pow.toNat
    ∃ addr endSt,
      Jvm.runJvmRes fbHooks (5 * (21 * cap + 3) + 342) FlatHashLifeCellStateKt_createFlatArena_prog
        (initFBState [(0, .i32 pow)]) = some (.heapRef addr, endSt) ∧
      endSt.heap.initEmptyCalled = true := by
  simpa using flat_createFlatArena_equiv_extra pow hpow 0

theorem flat_createFlatArena_pow0_equiv :
    ∃ addr endSt,
      Jvm.runJvmRes fbHooks 600 FlatHashLifeCellStateKt_createFlatArena_prog
        (initFBState [(0, .i32 0)]) = some (.heapRef addr, endSt) ∧
      endSt.heap.initEmptyCalled = true := by
  simpa using flat_createFlatArena_equiv_extra 0 (by decide) 138

theorem flat_ensureScratchFor_equiv
    (l4Count cellCount remapL4Size remapCellSize : UInt32)
    (hl4 : !l4Count.toBitVec.slt 0#32)
    (hcell : !(cellCount + 256).toBitVec.slt 0#32) :
    let needL4 : UInt32 := if (256 : UInt32).toBitVec.slt l4Count.toBitVec then l4Count else 256
    let needCell : UInt32 := cellCount + 256
    ∃ endSt,
      Jvm.runJvmRes fbHooks 60 FlatHashLifeCellStateKt_ensureScratchFor_prog
        (initFBState [(0, .ext (.arena 0)), (1, .ext (.arena 1))]
          { l4Count := l4Count, cellCount := cellCount,
            remapL4Size := remapL4Size, remapCellSize := remapCellSize }) =
        some (.unit, endSt) ∧
      endSt.heap.remapL4Size = (if remapL4Size.toBitVec.slt needL4.toBitVec then needL4 else remapL4Size) ∧
      endSt.heap.remapCellSize = (if remapCellSize.toBitVec.slt needCell.toBitVec then needCell else remapCellSize) := by
  dsimp only
  let needL4 : UInt32 := if (256 : UInt32).toBitVec.slt l4Count.toBitVec then l4Count else 256
  let needCell : UInt32 := cellCount + 256
  have hneedL4Pos : needL4.toBitVec.slt 0#32 = false := by
    dsimp only [needL4]; split
    · exact Bool.eq_false_iff.mpr (by simpa using hl4)
    · rfl
  have hneedCellPos : needCell.toBitVec.slt 0#32 = false := by
    dsimp only [needCell]
    exact Bool.eq_false_iff.mpr (by simpa using hcell)
  let hp0 : FlatBridgeHeap :=
    { l4Count := l4Count, cellCount := cellCount,
      remapL4Size := remapL4Size, remapCellSize := remapCellSize }
  let st0 := initFBState [(0, .ext (.arena 0)), (1, .ext (.arena 1))] hp0
  let locs16 := Jvm.setLocal st0.locals 2 (.i32 needL4)
  let jh16 : Jvm.JvmHeap FlatBridgeExt := { objects := #[.intArray (Array.replicate remapL4Size.toNat 0)] }
  have h0_16 : ∀ f,
      Jvm.runJvmRes fbHooks (f + 16) FlatHashLifeCellStateKt_ensureScratchFor_prog st0 =
      Jvm.runJvmRes fbHooks f FlatHashLifeCellStateKt_ensureScratchFor_prog
        ⟨16, [.i32 needL4, .i32 remapL4Size], locs16, jh16, hp0⟩ := by
    intro f
    have hraw :
        Jvm.runJvmRes fbHooks (f + 16) FlatHashLifeCellStateKt_ensureScratchFor_prog st0 =
        Jvm.runJvmRes fbHooks f FlatHashLifeCellStateKt_ensureScratchFor_prog
          ⟨16, [.i32 needL4, .i32 (UInt32.ofNat (Array.replicate remapL4Size.toNat (0 : UInt32)).size)],
            locs16, jh16, hp0⟩ := rfl
    rw [hraw, Array.size_replicate, UInt32.ofNat_toNat]
  have h21_fin : ∀ (f : Nat) (jh : Jvm.JvmHeap FlatBridgeExt) (rl4 : UInt32),
      ∃ endSt,
        Jvm.runJvmRes fbHooks (f + 20) FlatHashLifeCellStateKt_ensureScratchFor_prog
          ⟨21, [], locs16, jh, { hp0 with remapL4Size := rl4 }⟩ =
          some (.unit, endSt) ∧
        endSt.heap.remapL4Size = rl4 ∧
        endSt.heap.remapCellSize = (if remapCellSize.toBitVec.slt needCell.toBitVec then needCell else remapCellSize) := by
    intro f jh rl4
    let hp1 := { hp0 with remapL4Size := rl4 }
    let locs30 := Jvm.setLocal locs16 3 (.i32 needCell)
    let jh30 := (jh.alloc (.intArray (Array.replicate remapCellSize.toNat 0))).2
    have h21_30 :
        Jvm.runJvmRes fbHooks (f + 20) FlatHashLifeCellStateKt_ensureScratchFor_prog ⟨21, [], locs16, jh, hp1⟩ =
        Jvm.runJvmRes fbHooks (f + 11) FlatHashLifeCellStateKt_ensureScratchFor_prog
          ⟨30, [.i32 needCell, .i32 remapCellSize], locs30, jh30, hp1⟩ := by
      have hraw :
          Jvm.runJvmRes fbHooks (f + 20) FlatHashLifeCellStateKt_ensureScratchFor_prog ⟨21, [], locs16, jh, hp1⟩ =
          Jvm.runJvmRes fbHooks (f + 11) FlatHashLifeCellStateKt_ensureScratchFor_prog
            ⟨30, [.i32 needCell, .i32 (UInt32.ofNat (Array.replicate remapCellSize.toNat (0 : UInt32)).size)],
              locs30, jh30, hp1⟩ := by
        have h21_28 :
            Jvm.runJvmRes fbHooks (f + 20) FlatHashLifeCellStateKt_ensureScratchFor_prog ⟨21, [], locs16, jh, hp1⟩ =
            Jvm.runJvmRes fbHooks (f + 13) FlatHashLifeCellStateKt_ensureScratchFor_prog
              ⟨28, [.heapRef (jh.alloc (.intArray (Array.replicate remapCellSize.toNat 0))).1], locs30, jh30, hp1⟩ := rfl
        rw [h21_28]
        have hget : jh30.get? (jh.alloc (.intArray (Array.replicate remapCellSize.toNat 0))).1 =
            some (.intArray (Array.replicate remapCellSize.toNat 0)) := by
          cases jh with | mk objs statics =>
          simp [jh30, Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?]
        have hstep28 :
            Jvm.stepInstr fbHooks (.invokestatic "kotlin/UIntArray" "getSize-impl" "([I)I")
              ⟨28, [.heapRef (jh.alloc (.intArray (Array.replicate remapCellSize.toNat 0))).1], locs30, jh30, hp1⟩ =
            Sum.inl (some ⟨29, [.i32 (UInt32.ofNat (Array.replicate remapCellSize.toNat (0 : UInt32)).size)],
              locs30, jh30, hp1⟩) :=
          fb_step_getSize_uintArray hget
        rw [fb_runRes_nonbranch (by rfl) rfl hstep28]
        rfl
      rw [hraw, Array.size_replicate, UInt32.ofNat_toNat]
    rw [h21_30]
    have hsleEq : needCell.toBitVec.sle remapCellSize.toBitVec = !remapCellSize.toBitVec.slt needCell.toBitVec := by
      rw [BitVec.sle_eq_decide, BitVec.slt_eq_decide]
      by_cases h : remapCellSize.toBitVec.toInt < needCell.toBitVec.toInt <;> simp [h] <;> omega
    rw [Jvm.runJvmRes]
    dsimp only [FlatHashLifeCellStateKt_ensureScratchFor_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
    rw [hsleEq]
    cases hcmp : remapCellSize.toBitVec.slt needCell.toBitVec
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact ⟨_, rfl, rfl, rfl⟩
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
          Sum.inl (some ⟨35, [], locs30, jh34, { hp1 with remapCellSize := needCell }⟩) := by
        simpa [Array.size_replicate, UInt32.ofNat_toNat] using
          fb_step_setRemapCell (pc := 34) (arId := 0) (stk := []) (ls := locs30) (hp := hp1) hget34
      rw [fb_runRes_nonbranch (by rfl) rfl hstep34]
      exact ⟨_, rfl, rfl, rfl⟩
  change ∃ endSt, Jvm.runJvmRes fbHooks 60 FlatHashLifeCellStateKt_ensureScratchFor_prog st0 = some (.unit, endSt) ∧ _
  rw [show (60 : Nat) = 44 + 16 by omega, h0_16]
  have hsleL4 : needL4.toBitVec.sle remapL4Size.toBitVec = !remapL4Size.toBitVec.slt needL4.toBitVec := by
    rw [BitVec.sle_eq_decide, BitVec.slt_eq_decide]
    by_cases h : remapL4Size.toBitVec.toInt < needL4.toBitVec.toInt <;> simp [h] <;> omega
  rw [Jvm.runJvmRes]
  dsimp only [FlatHashLifeCellStateKt_ensureScratchFor_prog, Jvm.stepInstr,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
  rw [hsleL4]
  cases hcmpL4 : remapL4Size.toBitVec.slt needL4.toBitVec
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    exact h21_fin 23 jh16 remapL4Size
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
        Sum.inl (some ⟨21, [], locs16, jh20, { hp0 with remapL4Size := needL4 }⟩) := by
      have hget20 : jh20.get? 1 = some (.intArray (Array.replicate needL4.toNat 0)) := by
        simp [jh20, jh16, Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?]
      simpa [Array.size_replicate, UInt32.ofNat_toNat] using
        fb_step_setRemapL4 (pc := 20) (arId := 0) (stk := []) (ls := locs16) (hp := hp0) hget20
    rw [fb_runRes_nonbranch (by rfl) rfl hstep20]
    exact h21_fin 19 jh20 needL4

theorem flat_ensureScratchFor_grows_equiv :
    ∃ endSt,
      Jvm.runJvmRes fbHooks 60 FlatHashLifeCellStateKt_ensureScratchFor_prog
        (initFBState [(0, .ext (.arena 0)), (1, .ext (.arena 1))]
          { l4Count := 500, cellCount := 300, remapL4Size := 256, remapCellSize := 256 }) =
        some (.unit, endSt) ∧
      endSt.heap.remapL4Size = 500 ∧
      endSt.heap.remapCellSize = 556 :=
  ⟨_, rfl, rfl, rfl⟩

theorem flat_ensureScratchFor_noGrow_equiv :
    ∃ endSt,
      Jvm.runJvmRes fbHooks 60 FlatHashLifeCellStateKt_ensureScratchFor_prog
        (initFBState [(0, .ext (.arena 0)), (1, .ext (.arena 1))]
          { l4Count := 100, cellCount := 100, remapL4Size := 512, remapCellSize := 512 }) =
        some (.unit, endSt) ∧
      endSt.heap.remapL4Size = 512 ∧
      endSt.heap.remapCellSize = 512 :=
  ⟨_, rfl, rfl, rfl⟩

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

theorem flat_access_emitsPastX_and_Y_equiv (px py : Bool) :
    Jvm.runJvm fbHooks 10 FlatHashLifeCellStateKt_access_emitsAnyCellPastX_prog
      (initFBState [(0, .ext (.arena 0)), (1, .ext (.cursorStack false 0))] { emitsPastX := px }) =
      some (.i32 (if px then 1 else 0)) ∧
    Jvm.runJvm fbHooks 10 FlatHashLifeCellStateKt_access_emitsAnyCellPastY_prog
      (initFBState [(0, .ext (.arena 0)), (1, .ext (.cursorStack false 0))] { emitsPastY := py }) =
      some (.i32 (if py then 1 else 0)) := by
  cases px <;> cases py <;> exact ⟨rfl, rfl⟩

theorem flat_buildQuadtreeBottomUp_maxSize_throws :
    Jvm.runJvm fbHooks 40 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
      (initFBState [(0, .ext (.cellState [] (some 2147483647))), (1, .ext (.arena 0))]) = none := rfl

theorem flat_buildQuadtreeBottomUp_empty_equiv (rid : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes fbHooks 180 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
        (initFBState [(0, .ext (.cellState [] none)), (1, .ext (.arena 0))] { internRes := rid }) =
      some (.ext (.pairVal (.boxedOffset 0) (.boxedUInt rid)), endSt) := by
  have hstep :
      ∃ endSt,
        Jvm.runJvmResFast fbHooks 180 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          0 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          (initFBState [(0, .ext (.cellState [] none)), (1, .ext (.arena 0))] { internRes := rid }) =
        some (.ext (.pairVal (.boxedOffset
          (UInt64.ofBitVec ((keyCoordinateModel flatKeyBias).toBitVec.signExtend 64) <<< 32 |||
            (keyCoordinateModel flatKeyBias).toUInt64))
          (.boxedUInt rid)), endSt) :=
    ⟨_, rfl⟩
  obtain ⟨endSt, hfast⟩ := hstep
  have hrun := Jvm.runJvmRes_of_runJvmResFast0 fbHooks 180 _ _ _ rfl hfast
  refine ⟨endSt, ?_⟩
  rw [hrun, i2l_shl32]
  rfl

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
    (heq : Jvm.JvmVal.refEq? H.beqRefExt a b = some true) :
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
    (hne : Jvm.JvmVal.refEq? H.beqRefExt a b = some false) :
    Jvm.runJvmRes H (fuel + 1) prog st = Jvm.runJvmRes H fuel prog { st with pc := target, stack := rest } := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hpc]
  dsimp only
  rw [hstk]
  dsimp only
  rw [hne]

theorem flat_buildQuadtreeBottomUp_nonEmpty_equiv
    (c1 c2 : UInt64) (rid : UInt32) (cellsFn : Array UInt64 → UInt64 × UInt64 × Nat) :
    let res := cellsFn #[cellKeyOfModel c1, cellKeyOfModel c2]
    ∃ endSt,
      Jvm.runJvmRes fbHooks 240 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
        (initFBState [(0, .ext (.cellState [c1, c2] none)), (1, .ext (.arena 0))]
          { internRes := rid, cellsToMacroCellFn := cellsFn }) =
        some (.ext (.pairVal (.boxedOffset (packIntOffset (keyCoordinateModel res.1) (keyCoordinateModel res.2.1)))
          (.boxedUInt rid)), endSt) ∧
      endSt.jvmHeap.get? 0 = some (.longArray #[cellKeyOfModel c1, cellKeyOfModel c2]) := by
  dsimp only
  let res := cellsFn #[cellKeyOfModel c1, cellKeyOfModel c2]
  have hstep :
      ∃ endSt,
        Jvm.runJvmResFast fbHooks 240 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          0 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          (initFBState [(0, .ext (.cellState [c1, c2] none)), (1, .ext (.arena 0))]
            { internRes := rid, cellsToMacroCellFn := cellsFn }) =
          some (.ext (.pairVal (.boxedOffset
            (UInt64.ofBitVec ((keyCoordinateModel res.1).toBitVec.signExtend 64) <<< 32 |||
              (keyCoordinateModel res.2.1).toUInt64))
            (.boxedUInt rid)), endSt) ∧
        endSt.jvmHeap.get? 0 = some (.longArray #[cellKeyOfModel c1, cellKeyOfModel c2]) :=
    ⟨_, rfl, rfl⟩
  obtain ⟨endSt, hfast, harr⟩ := hstep
  have hrun := Jvm.runJvmRes_of_runJvmResFast0 fbHooks 240 _ _ _ rfl hfast
  refine ⟨endSt, ?_, harr⟩
  rw [hrun]
  unfold packIntOffset
  rw [i2l_shl32, u32_toUInt64_and_low32]

theorem flat_internMacroCellDag_level4_ok_equiv (off : UInt64) (nw ne sw se : UInt64) (x y : UInt32) :
    Jvm.runJvm fbHooks 180 FlatHashLifeCellStateKt_internMacroCellDag_prog
      (initFBState [(0, .ext (.hashLifeState off (.level4 nw ne sw se))), (1, .ext (.arena 0))]
        { importLevel4Res := (x, y, 7) }) =
    some (.ext (.pairVal (.boxedOffset (packIntOffset x y)) (.boxedUInt 7))) := by
  have hfast :
      ∃ endSt,
        Jvm.runJvmResFast fbHooks 180 FlatHashLifeCellStateKt_internMacroCellDag_prog
          0 FlatHashLifeCellStateKt_internMacroCellDag_prog
          (initFBState [(0, .ext (.hashLifeState off (.level4 nw ne sw se))), (1, .ext (.arena 0))]
            { importLevel4Res := (x, y, 7) }) =
        some (.ext (.pairVal (.boxedOffset
          (UInt64.ofBitVec (x.toBitVec.signExtend 64) <<< 32 ||| y.toUInt64)) (.boxedUInt 7)), endSt) :=
    ⟨_, rfl⟩
  obtain ⟨endSt, hstep⟩ := hfast
  rw [fb_runJvm_eq_runJvmRes, Jvm.runJvmRes_of_runJvmResFast0 fbHooks 180 _ _ _ rfl hstep]
  dsimp only [Option.map]
  unfold packIntOffset
  rw [i2l_shl32, u32_toUInt64_and_low32]

theorem flat_internMacroCellDag_overflow_null_equiv :
    Jvm.runJvm fbHooks 40 FlatHashLifeCellStateKt_internMacroCellDag_prog
      (initFBState [(0, .ext (.hashLifeState 0 (.macroCell 0))), (1, .ext (.arena 0))]
        { internRes := 4294967295, overflow := 1 }) = some .null := rfl

theorem flat_internMacroCellDag_intern_memoHit_equiv (mcId : Nat) (cached : UInt32) :
    let (mapAddr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance "java/util/LinkedHashMap" [])
    Jvm.runJvm fbHooks 40 FlatHashLifeCellStateKt_internMacroCellDag_intern_prog
      (initFBState [(0, .heapRef mapAddr), (1, .ext (.arena 0)), (2, .ext (.macroCell mcId))]
        { memoGetRes := some cached } jh) = some (.i32 cached) := rfl

theorem flat_internMacroCellDag_intern_miss_leaf_equiv (mcId : Nat) (res : UInt32) :
    let (mapAddr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance "java/util/LinkedHashMap" [])
    Jvm.runJvm fbHooks 60 FlatHashLifeCellStateKt_internMacroCellDag_intern_prog
      (initFBState [(0, .heapRef mapAddr), (1, .ext (.arena 0)), (2, .ext (.macroCell mcId))]
        { memoGetRes := none, importNeedsChildrenRes := false, importNodeRes := res } jh) =
    some (.i32 res) := rfl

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

theorem flat_state_init1_and_clinit_equiv (off : UInt64) (rid : UInt32) (arId : Nat) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance flatStateCls [])
    (∃ endSt,
      Jvm.runJvmRes fbHooks 20 FlatHashLifeCellState_init_1_prog
        (initFBState [(0, .heapRef addr), (1, .i64 off), (3, .i32 rid), (4, .ext (.arena arId))] {} jh) =
        some (.unit, endSt)) ∧
    Jvm.runJvm fbHooks 5 FlatHashLifeCellState_clinit_prog (initFBState []) = some .unit :=
  ⟨⟨_, rfl⟩, rfl⟩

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

theorem flat_state_fitsInIntRange_equiv (off : UInt64) (rid : UInt32) (rf px py : Bool) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))])
    Jvm.runJvm fbHooks 60 FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog
      (initFBState [(0, .heapRef addr)] { rootFits := rf, emitsPastX := px, emitsPastY := py } jh) =
    some (.i32 (if fitsInIntRangeModel rf px py then 1 else 0)) := by
  cases rf <;> cases px <;> cases py <;> rfl

theorem flat_state_containsOffset_and_access_equiv (off elem : UInt64) (rid : UInt32) (res : Bool) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))])
    Jvm.runJvm fbHooks 35 FlatHashLifeCellState_containsOffset_prog
      (initFBState [(0, .heapRef addr), (1, .i64 elem)] { containsCellRes := res } jh) =
      some (.i32 (if res then 1 else 0)) ∧
    Jvm.runJvm fbHooks 15 FlatHashLifeCellState_access_containsOffset_prog
      (initFBState [(0, .heapRef addr), (1, .i64 elem)] { containsCellRes := res } jh) =
      some (.i32 (if res then 1 else 0)) := by
  cases res <;> exact ⟨rfl, rfl⟩

theorem flat_state_offsetBy_fits_equiv (off delta : UInt64) (rid : UInt32) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))])
    ∃ newAddr endSt,
      Jvm.runJvmRes fbHooks 40 FlatHashLifeCellState_offsetBy_prog
        (initFBState [(0, .heapRef addr), (1, .i64 delta)] { rootFits := true } jh) =
        some (.heapRef newAddr, endSt) ∧
      fbGetField? endSt.jvmHeap newAddr "offset" = some (.i64 (addIntOffset off delta)) :=
  ⟨1, _, rfl, rfl⟩

def fbOffsetFallbackAcc (delta : UInt64) (acc : List UInt64) : List UInt64 → List UInt64
  | [] => acc
  | c :: rest =>
    let shifted := addIntOffset c delta
    let acc' := if !acc.contains shifted then acc ++ [shifted] else acc
    fbOffsetFallbackAcc delta acc' rest

theorem flat_state_offsetBy_fallback_list_equiv_extra
    (off delta : UInt64) (rid : UInt32) (cells : List UInt64)
    (rf px py : Bool) (hfail : fitsInIntRangeModel rf px py = false) (extra : Nat) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet cells none))])
    Jvm.runJvm fbHooks (23 * cells.length + 40 + extra) FlatHashLifeCellState_offsetBy_prog
      (initFBState [(0, .heapRef addr), (1, .i64 delta)]
        { rootFits := rf, emitsPastX := px, emitsPastY := py } jh) =
    some (.ext (.cellState (fbOffsetFallbackAcc delta [] cells) none)) := by
  dsimp only
  let hp0 : FlatBridgeHeap := { rootFits := rf, emitsPastX := px, emitsPastY := py }
  let jh0 : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet cells none))]] }
  let st0 := initFBState [(0, .heapRef 0), (1, .i64 delta)] hp0 jh0
  let jhLoop : Jvm.JvmHeap FlatBridgeExt :=
    { objects := #[
        .instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
          ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet cells none))],
        .instance flatStateCls [("offset", .i64 (addIntOffset off delta)), ("rootNodeId", .i32 rid),
          ("arena", .ext (.arena 0))],
        .instance "java/util/HashSet" [("setId", .i32 0)]
      ] }
  let locsLoop := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
    3 (.heapRef 1)) 4 (.ext (.offsetSet cells none))) 5 (.heapRef 2)) 6 (.i32 0)) 7 (.ext (.iterRef 0))
  have hpre : ∀ f,
      Jvm.runJvmRes fbHooks (f + 30) FlatHashLifeCellState_offsetBy_prog st0 =
      Jvm.runJvmRes fbHooks f FlatHashLifeCellState_offsetBy_prog
        ⟨33, [], locsLoop, jhLoop,
          { hp0 with
            hashSets := [(0, [])], nextHashSetId := 1,
            iters := [(0, cells.map (fun p => .ext (.boxedOffset p)))], nextIterId := 1 }⟩ := by
    intro f
    have h0_15 :
        Jvm.runJvmRes fbHooks (f + 30) FlatHashLifeCellState_offsetBy_prog st0 =
        Jvm.runJvmRes fbHooks (f + 15) FlatHashLifeCellState_offsetBy_prog
          ⟨15, [.i32 (if fitsInIntRangeModel rf px py then 1 else 0)],
            Jvm.setLocal st0.locals 3 (.heapRef 1),
            { objects := #[
                .instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
                  ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet cells none))],
                .instance flatStateCls [("offset", .i64 (addIntOffset off delta)), ("rootNodeId", .i32 rid),
                  ("arena", .ext (.arena 0))]
              ] }, hp0⟩ := rfl
    rw [h0_15, hfail]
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
    (rf px py : Bool) (hfail : fitsInIntRangeModel rf px py = false) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet cells none))])
    Jvm.runJvm fbHooks (23 * cells.length + 40) FlatHashLifeCellState_offsetBy_prog
      (initFBState [(0, .heapRef addr), (1, .i64 delta)]
        { rootFits := rf, emitsPastX := px, emitsPastY := py } jh) =
    some (.ext (.cellState (fbOffsetFallbackAcc delta [] cells) none)) := by
  simpa using flat_state_offsetBy_fallback_list_equiv_extra off delta rid cells rf px py hfail 0

theorem flat_state_offsetBy_fallback_equiv (off delta c : UInt64) (rid : UInt32) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet [c] none))])
    Jvm.runJvm fbHooks 120 FlatHashLifeCellState_offsetBy_prog
      (initFBState [(0, .heapRef addr), (1, .i64 delta)]
        { rootFits := false, emitsPastX := true } jh) =
    some (.ext (.cellState [addIntOffset c delta] none)) := by
  simpa [fbOffsetFallbackAcc] using
    flat_state_offsetBy_fallback_list_equiv_extra off delta rid [c] false true false rfl 57

theorem flat_state_offsetBy_fallback_twoCells_equiv (off delta c1 c2 : UInt64) (rid : UInt32)
    (hne : addIntOffset c1 delta ≠ addIntOffset c2 delta) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet [c1, c2] none))])
    Jvm.runJvm fbHooks 160 FlatHashLifeCellState_offsetBy_prog
      (initFBState [(0, .heapRef addr), (1, .i64 delta)]
        { rootFits := false, emitsPastX := true } jh) =
    some (.ext (.cellState [addIntOffset c1 delta, addIntOffset c2 delta] none)) := by
  simpa [fbOffsetFallbackAcc, Ne.symm hne] using
    flat_state_offsetBy_fallback_list_equiv_extra off delta rid [c1, c2] false true false rfl 74

theorem flat_state_withCell_noop_equiv (off elem : UInt64) (rid : UInt32) (b : Bool) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))])
    Jvm.runJvm fbHooks 25 FlatHashLifeCellState_withCell_prog
      (initFBState [(0, .heapRef addr), (1, .i64 elem), (3, .i32 (if b then 1 else 0))]
        { containsCellRes := b } jh) =
    some (.heapRef addr) := by
  cases b <;> rfl

theorem flat_state_withCell_update_equiv (off elem : UInt64) (rid : UInt32) (b : Bool)
    (fn : UInt64 → Bool → List UInt64) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))])
    Jvm.runJvm fbHooks 30 FlatHashLifeCellState_withCell_prog
      (initFBState [(0, .heapRef addr), (1, .i64 elem), (3, .i32 (if b then 1 else 0))]
        { containsCellRes := !b, withCellFn := fn } jh) =
    some (.ext (.cellState (fn elem b) none)) := by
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
        some (.i64 (keyCellModel (leafFn x0 y0 (ctz64 mask))), endSt) ∧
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
    change Sum.inl (some { stAtHasNext with pc := 2, stack := [Jvm.JvmVal.i32 (if mask != 0 then 1 else 0)] }) =
      Sum.inl (some stAfterHasNext)
    rw [hne]
    rfl
  change ∃ endSt, Jvm.runJvmRes fbHooks 60 CellCursorIterator_next_prog st0 =
      some (.i64 (keyCellModel (leafFn x0 y0 (ctz64 mask))), endSt) ∧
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
        (congrArg some (beq_self_eq_true (FlatBridgeExt.macroCell id2)))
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
    have hneExt : FlatBridgeExt.macroCell id2 ≠ FlatBridgeExt.macroCell id1 := by
      intro heq
      injection heq with h'
      have ht : (id2 == id1) = true := beq_iff_eq.mpr h'
      rw [h] at ht
      contradiction
    have hcmp : Jvm.runJvmRes fbHooks 17 IdentityKey_equals_prog stAtCmp =
        Jvm.runJvmRes fbHooks 16 IdentityKey_equals_prog { stAtCmp with pc := 11, stack := [] } :=
      runJvmRes_if_acmpne_ne fbHooks 16 11 IdentityKey_equals_prog stAtCmp
        (.ext (.macroCell id2)) (.ext (.macroCell id1)) [] rfl rfl
        (congrArg some (beq_false_of_ne hneExt))
    change ∃ endSt, Jvm.runJvmRes fbHooks 25 IdentityKey_equals_prog st0 = some (.i32 0, endSt)
    rw [hpre, hcmp]
    exact ⟨_, rfl⟩

end Algorithm.KotlinJvmVerification

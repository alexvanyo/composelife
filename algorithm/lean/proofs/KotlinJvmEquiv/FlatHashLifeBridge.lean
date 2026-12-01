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
  | "kotlin/collections/CollectionsKt", "toSet", _, [.ext (.offsetSet _ _)] =>
    some (some (.str "..."), st.jvmHeap, st.heap)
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
      | .boxedUInt _, "kotlin/UInt"
      | .boxedUInt _, "java/lang/Number" => some (.ext e)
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
          some (some (.ext (.pairVal (.boxedUInt x) (.pairVal (.boxedUInt y) (.boxedUInt rid)))), st.jvmHeap, st.heap)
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
          some (some (.i32 (if st.heap.rootFits then 1 else 0)), st.jvmHeap, st.heap)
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
      | "java/lang/Number", "intValue", [.ext (.boxedUInt v)] =>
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
    (invokeDynamic := fun st bsmKind bsmArg _ args =>
      match bsmKind, bsmArg, args with
      | "makeConcatWithConstants", "FlatHashLifeCellState(\x01)", [.str s] =>
        some (some (.str ("FlatHashLifeCellState(" ++ s ++ ")")), st.jvmHeap, st.heap)
      | _, _, _ => none)

theorem flat_createFlatArena_pow0_equiv :
    ∃ addr endSt,
      Jvm.runJvmRes fbHooks 600 FlatHashLifeCellStateKt_createFlatArena_prog
        (initFBState [(0, .i32 0)]) = some (.heapRef addr, endSt) ∧
      endSt.heap.initEmptyCalled = true :=
  ⟨_, _, rfl, rfl⟩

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
        Jvm.runJvmRes fbHooks 180 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          (initFBState [(0, .ext (.cellState [] none)), (1, .ext (.arena 0))] { internRes := rid }) =
        some (.ext (.pairVal (.boxedOffset
          (UInt64.ofBitVec ((keyCoordinateModel flatKeyBias).toBitVec.signExtend 64) <<< 32 |||
            (UInt64.ofBitVec ((keyCoordinateModel flatKeyBias).toBitVec.signExtend 64) &&& 4294967295)))
          (.boxedUInt rid)), endSt) :=
    ⟨_, rfl⟩
  obtain ⟨endSt, hrun⟩ := hstep
  refine ⟨endSt, ?_⟩
  rw [hrun, i2l_shl32, i2l_and_low32]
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
        Jvm.runJvmRes fbHooks 240 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
          (initFBState [(0, .ext (.cellState [c1, c2] none)), (1, .ext (.arena 0))]
            { internRes := rid, cellsToMacroCellFn := cellsFn }) =
          some (.ext (.pairVal (.boxedOffset
            (UInt64.ofBitVec ((keyCoordinateModel res.1).toBitVec.signExtend 64) <<< 32 |||
              (UInt64.ofBitVec ((keyCoordinateModel res.2.1).toBitVec.signExtend 64) &&& 4294967295)))
            (.boxedUInt rid)), endSt) ∧
        endSt.jvmHeap.get? 0 = some (.longArray #[cellKeyOfModel c1, cellKeyOfModel c2]) :=
    ⟨_, rfl, rfl⟩
  obtain ⟨endSt, hrun, harr⟩ := hstep
  refine ⟨endSt, ?_, harr⟩
  rw [hrun]
  unfold packIntOffset
  rw [i2l_shl32, i2l_and_low32, u32_toUInt64_and_low32]

theorem flat_internMacroCellDag_level4_ok_equiv (off : UInt64) (nw ne sw se : UInt64) (x y : UInt32) :
    Jvm.runJvm fbHooks 180 FlatHashLifeCellStateKt_internMacroCellDag_prog
      (initFBState [(0, .ext (.hashLifeState off (.level4 nw ne sw se))), (1, .ext (.arena 0))]
        { importLevel4Res := (x, y, 7) }) =
    some (.ext (.pairVal (.boxedOffset (packIntOffset x y)) (.boxedUInt 7))) := by
  have hstep :
      Jvm.runJvm fbHooks 180 FlatHashLifeCellStateKt_internMacroCellDag_prog
        (initFBState [(0, .ext (.hashLifeState off (.level4 nw ne sw se))), (1, .ext (.arena 0))]
          { importLevel4Res := (x, y, 7) }) =
      some (.ext (.pairVal (.boxedOffset
        (UInt64.ofBitVec (x.toBitVec.signExtend 64) <<< 32 |||
          (UInt64.ofBitVec (y.toBitVec.signExtend 64) &&& 4294967295))) (.boxedUInt 7))) := rfl
  rw [hstep]
  unfold packIntOffset
  rw [i2l_shl32, i2l_and_low32, u32_toUInt64_and_low32]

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
      some (.str "FlatHashLifeCellState(...)") :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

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

theorem flat_state_offsetBy_fallback_equiv (off delta c : UInt64) (rid : UInt32) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet [c] none))])
    Jvm.runJvm fbHooks 120 FlatHashLifeCellState_offsetBy_prog
      (initFBState [(0, .heapRef addr), (1, .i64 delta)] { rootFits := false } jh) =
    some (.ext (.cellState [addIntOffset c delta] none)) := rfl

theorem flat_state_offsetBy_fallback_twoCells_equiv (off delta c1 c2 : UInt64) (rid : UInt32)
    (hne : addIntOffset c1 delta ≠ addIntOffset c2 delta) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet [c1, c2] none))])
    Jvm.runJvm fbHooks 160 FlatHashLifeCellState_offsetBy_prog
      (initFBState [(0, .heapRef addr), (1, .i64 delta)] { rootFits := false } jh) =
    some (.ext (.cellState [addIntOffset c1 delta, addIntOffset c2 delta] none)) := by
  dsimp only
  have hstep :
      Jvm.runJvm fbHooks 160 FlatHashLifeCellState_offsetBy_prog
        (initFBState [(0, .heapRef 0), (1, .i64 delta)] { rootFits := false }
          ({ objects := #[.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
            ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet [c1, c2] none))]] })) =
      some (.ext (.cellState
        (if !([addIntOffset c1 delta].contains (addIntOffset c2 delta)) then
          [addIntOffset c1 delta, addIntOffset c2 delta]
        else [addIntOffset c1 delta]) none)) := rfl
  have hcontains : [addIntOffset c1 delta].contains (addIntOffset c2 delta) = false := by
    rw [List.contains_cons, List.contains_nil, beq_false_of_ne hne.symm]
    rfl
  change Jvm.runJvm fbHooks 160 FlatHashLifeCellState_offsetBy_prog
      (initFBState [(0, .heapRef 0), (1, .i64 delta)] { rootFits := false }
        ({ objects := #[.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
          ("arena", .ext (.arena 0)), ("aliveCells", .ext (.offsetSet [c1, c2] none))]] })) =
    some (.ext (.cellState [addIntOffset c1 delta, addIntOffset c2 delta] none))
  rw [hstep, hcontains]
  rfl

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
    some (.i32 0) := rfl

theorem flat_cursor_hasNext_nullExpectedCount_done_equiv :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance cursorCls [("stack", .ext (.cursorStack true 0)), ("mask", .i64 0),
        ("expectedCount", .null), ("count", .i64 3)])
    Jvm.runJvm fbHooks 50 CellCursorIterator_hasNext_prog (initFBState [(0, .heapRef addr)] {} jh) =
    some (.i32 0) := rfl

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
    some (.i32 0) := rfl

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

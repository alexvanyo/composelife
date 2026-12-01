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

import models.PeriodUntilModel

namespace TimeUtil.Model

/-! ### Bit-Vector & Two's-Complement Arithmetic Helpers -/

private theorem int32_bounds (x : Int32) :
    -(2 ^ 31 : Int) ≤ x.toInt ∧ x.toInt < (2 ^ 31 : Int) := by
  have h1 := x.toBitVec.le_toInt
  have h2 := x.toBitVec.toInt_lt
  change -(2 ^ (32 - 1) : Int) ≤ x.toInt at h1
  change x.toInt < (2 ^ (32 - 1) : Int) at h2
  omega

private theorem int64_bounds (x : Int64) :
    -(2 ^ 63 : Int) ≤ x.toInt ∧ x.toInt < (2 ^ 63 : Int) := by
  have h1 := x.toBitVec.le_toInt
  have h2 := x.toBitVec.toInt_lt
  change -(2 ^ (64 - 1) : Int) ≤ x.toInt at h1
  change x.toInt < (2 ^ (64 - 1) : Int) at h2
  omega

private theorem int64_ofInt_toInt {n : Int}
    (hlo : -(2 ^ 63 : Int) ≤ n) (hhi : n < (2 ^ 63 : Int)) :
    (Int64.ofInt n).toInt = n := by
  change (BitVec.ofInt 64 n).toInt = n
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two] <;> omega

private theorem int64_add_toInt {a b : Int64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < (2 ^ 63 : Int)) :
    (a + b).toInt = a.toInt + b.toInt := by
  change (a.toBitVec + b.toBitVec).toInt = a.toBitVec.toInt + b.toBitVec.toInt
  have hlo' : -(2 ^ 63 : Int) ≤ a.toBitVec.toInt + b.toBitVec.toInt := hlo
  have hhi' : a.toBitVec.toInt + b.toBitVec.toInt < (2 ^ 63 : Int) := hhi
  rw [BitVec.toInt_add, Int.bmod_eq_of_le_mul_two] <;> omega

private theorem int64_ofInt_eq_of_toInt {a : Int64} {n : Int}
    (h : a.toInt = n) : a = Int64.ofInt n := by
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toInt_eq
  have hb := int64_bounds a
  rw [show (Int64.ofInt n).toBitVec.toInt = (Int64.ofInt n).toInt from rfl]
  rw [int64_ofInt_toInt (by omega) (by omega)]
  exact h

private theorem duration_ofNanos_isInNanos (x : Int64) :
    (Duration.ofNanos x).isInNanos = true := by
  dsimp only [Duration.isInNanos, Duration.ofNanos]
  have h0 : ((x.toUInt64 <<< 1) &&& 1) = 0 := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    change ((x.toUInt64.toBitVec <<< 1) &&& 1#64).toNat = 0
    rw [BitVec.toNat_and, BitVec.toNat_shiftLeft]
    have hx : (x.toUInt64.toBitVec.toNat * 2) % 2 ^ 64 % 2 = 0 := by omega
    simp [Nat.and_one_is_mod, Nat.shiftLeft_eq]
  rw [show ((x.toUInt64 <<< 1).toInt64.toUInt64) = (x.toUInt64 <<< 1) from rfl]
  rw [h0]
  rfl

private theorem duration_ofNanos_rawUnits {x : Int64}
    (hlo : -(2 ^ 62 : Int) ≤ x.toInt) (hhi : x.toInt < (2 ^ 62 : Int)) :
    (Duration.ofNanos x).rawUnits = x := by
  dsimp only [Duration.rawUnits, Duration.ofNanos]
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toInt_eq
  have hb : (x.toUInt64 <<< 1).toInt64.toBitVec = x.toBitVec <<< 1 := rfl
  change (Int64.ofInt ((x.toUInt64 <<< 1).toInt64.toBitVec.sshiftRight 1).toInt).toInt = x.toInt
  rw [hb]
  have hbv : (x.toBitVec <<< 1).sshiftRight 1 = x.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight]
    have hnotle : (!decide (64 ≤ i)) = true := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
    rw [hnotle, Bool.true_and]
    by_cases hlt : 1 + i < 64
    · simp only [hlt, ↓reduceIte, BitVec.getLsbD_shiftLeft, decide_true, Bool.true_and]
      have h2 : (!decide (1 + i < 1)) = true := by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
      rw [h2, Bool.true_and, Nat.add_sub_cancel_left]
    · have hi63 : i = 63 := by omega
      simp only [hlt, ↓reduceIte]
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
      simp only [show (64 - 1 : Nat) = 63 from rfl, show (!decide (63 < 1)) = true from rfl,
        show (63 - 1 : Nat) = 62 from rfl]
      have hmsb63 : x.toBitVec.getLsbD 63 = x.toBitVec.msb := by
        rw [BitVec.msb_eq_getLsbD_last]
      rw [hi63, hmsb63]
      cases hm : x.toBitVec.msb
      · have hlt262 : x.toBitVec.toNat < 2 ^ 62 := by
          have := BitVec.toInt_eq_toNat_cond x.toBitVec
          have hmsb_f : ¬ (2 ^ 63 ≤ x.toBitVec.toNat) := by
            rw [BitVec.msb_eq_toNat, decide_eq_false_iff_not] at hm; exact hm
          have hxint : x.toBitVec.toInt = ↑x.toBitVec.toNat := by
            rw [this, ite_eq_left (by omega)]
          have hhi' : x.toBitVec.toInt < 2 ^ 62 := hhi
          omega
        change x.toBitVec.toNat.testBit 62 = false
        have hdiv : (x.toBitVec.toNat / 2 ^ 62) % 2 = 0 := by
          rw [Nat.div_eq_of_lt hlt262]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
        rfl
      · have hge3262 : 3 * 2 ^ 62 ≤ x.toBitVec.toNat ∧ x.toBitVec.toNat < 2 ^ 64 := by
          have := BitVec.toInt_eq_toNat_cond x.toBitVec
          have hmsb_t : 2 ^ 63 ≤ x.toBitVec.toNat := by
            rw [BitVec.msb_eq_toNat, decide_eq_true_eq] at hm; exact hm
          have hlt64 : x.toBitVec.toNat < 2 ^ 64 := x.toBitVec.isLt
          have hxint : x.toBitVec.toInt = ↑x.toBitVec.toNat - 2 ^ 64 := by
            rw [this, ite_eq_right (by omega)]; rfl
          have hlo' : -(2 ^ 62 : Int) ≤ x.toBitVec.toInt := hlo
          omega
        change x.toBitVec.toNat.testBit 62 = true
        have hdiv : (x.toBitVec.toNat / 2 ^ 62) % 2 = 1 := by
          have hd : x.toBitVec.toNat / 2 ^ 62 = 3 := by omega
          rw [hd]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
        rfl
  rw [hbv]
  change (Int64.ofInt x.toInt).toInt = x.toInt
  exact int64_ofInt_toInt (by omega) (by omega)

private theorem duration_ofNanos_inWholeNanoseconds {x : Int64}
    (hlo : -(4611686018426999999 : Int) ≤ x.toInt) (hhi : x.toInt ≤ 4611686018426999999) :
    (Duration.ofNanos x).inWholeNanoseconds = x := by
  dsimp only [Duration.inWholeNanoseconds]
  rw [duration_ofNanos_isInNanos]
  exact duration_ofNanos_rawUnits (by omega) (by omega)

private theorem duration_ofNanos_plus_zero {x : Int64}
    (hlo : -(4611686018426999999 : Int) ≤ x.toInt) (hhi : x.toInt ≤ 4611686018426999999) :
    Duration.plus (Duration.ofNanos x) Duration.zero = Duration.ofNanos x := by
  have hz_in : Duration.zero.isInNanos = true := rfl
  have hz_raw : Duration.zero.rawUnits = 0 := rfl
  have hx_in : (Duration.ofNanos x).isInNanos = true := duration_ofNanos_isInNanos x
  have hx_raw : (Duration.ofNanos x).rawUnits = x := duration_ofNanos_rawUnits (by omega) (by omega)
  dsimp only [Duration.plus, Duration.plus?]
  rw [hx_in, hz_in, hx_raw, hz_raw]
  simp [Duration.ofNanosNormalized, hlo, hhi]

/-! ### `totalNanosecondsModel` Exactness and Additivity -/

theorem totalNanosecondsModel_exact_bounded_Impl (p : DateTimePeriodModel)
    (hm : -(76861433 : Int) ≤ p.minutes.toInt ∧ p.minutes.toInt ≤ 76861433)
    (hh : -(1281023 : Int) ≤ p.hours.toInt ∧ p.hours.toInt ≤ 1281023)
    (hsum :
      -(2 ^ 63 : Int) ≤
        p.nanoseconds.toInt + 1000000000 * (p.seconds.toInt + 60 * p.minutes.toInt + 3600 * p.hours.toInt) ∧
      p.nanoseconds.toInt + 1000000000 * (p.seconds.toInt + 60 * p.minutes.toInt + 3600 * p.hours.toInt) <
        (2 ^ 63 : Int)) :
    (totalNanosecondsModel p).toInt =
      p.nanoseconds.toInt + 1000000000 * (p.seconds.toInt + 60 * p.minutes.toInt + 3600 * p.hours.toInt) := by
  have hns_b := int32_bounds p.nanoseconds
  have hs_b := int32_bounds p.seconds
  have hns_i : (Int64.ofInt p.nanoseconds.toInt).toInt = p.nanoseconds.toInt :=
    int64_ofInt_toInt (by omega) (by omega)
  have hs_dur : Duration.ofIntUnit p.seconds .seconds =
      Duration.ofNanos (Int64.ofInt (p.seconds.toInt * 1000000000)) := by
    dsimp only [Duration.ofIntUnit, Duration.ofLongUnit]
    have hsi : (Int64.ofInt p.seconds.toInt).toInt = p.seconds.toInt :=
      int64_ofInt_toInt (by omega) (by omega)
    rw [hsi]
    simp only [show (-(4611686018 : Int) ≤ p.seconds.toInt ∧ p.seconds.toInt ≤ 4611686018) from by omega,
      and_self, ↓reduceIte]
  have hs_ns : (Duration.ofIntUnit p.seconds .seconds).inWholeNanoseconds =
      Int64.ofInt (p.seconds.toInt * 1000000000) := by
    rw [hs_dur]
    apply duration_ofNanos_inWholeNanoseconds <;>
      rw [int64_ofInt_toInt (by omega) (by omega)] <;> omega
  have hs_val : (Duration.ofIntUnit p.seconds .seconds).inWholeNanoseconds.toInt =
      p.seconds.toInt * 1000000000 := by
    rw [hs_ns]
    exact int64_ofInt_toInt (by omega) (by omega)
  have hm_dur : Duration.ofIntUnit p.minutes .minutes =
      Duration.ofNanos (Int64.ofInt (p.minutes.toInt * 60000000000)) := by
    dsimp only [Duration.ofIntUnit, Duration.ofLongUnit]
    have hmi : (Int64.ofInt p.minutes.toInt).toInt = p.minutes.toInt :=
      int64_ofInt_toInt (by omega) (by omega)
    rw [hmi]
    simp only [hm, and_self, ↓reduceIte]
  have hm_ns : (Duration.ofIntUnit p.minutes .minutes).inWholeNanoseconds =
      Int64.ofInt (p.minutes.toInt * 60000000000) := by
    rw [hm_dur]
    apply duration_ofNanos_inWholeNanoseconds <;>
      rw [int64_ofInt_toInt (by omega) (by omega)] <;> omega
  have hm_val : (Duration.ofIntUnit p.minutes .minutes).inWholeNanoseconds.toInt =
      p.minutes.toInt * 60000000000 := by
    rw [hm_ns]
    exact int64_ofInt_toInt (by omega) (by omega)
  have hh_dur : Duration.ofIntUnit p.hours .hours =
      Duration.ofNanos (Int64.ofInt (p.hours.toInt * 3600000000000)) := by
    dsimp only [Duration.ofIntUnit, Duration.ofLongUnit]
    have hhi : (Int64.ofInt p.hours.toInt).toInt = p.hours.toInt :=
      int64_ofInt_toInt (by omega) (by omega)
    rw [hhi]
    simp only [hh, and_self, ↓reduceIte]
  have hh_ns : (Duration.ofIntUnit p.hours .hours).inWholeNanoseconds =
      Int64.ofInt (p.hours.toInt * 3600000000000) := by
    rw [hh_dur]
    apply duration_ofNanos_inWholeNanoseconds <;>
      rw [int64_ofInt_toInt (by omega) (by omega)] <;> omega
  have hh_val : (Duration.ofIntUnit p.hours .hours).inWholeNanoseconds.toInt =
      p.hours.toInt * 3600000000000 := by
    rw [hh_ns]
    exact int64_ofInt_toInt (by omega) (by omega)
  dsimp only [totalNanosecondsModel]
  have h1 : (Int64.ofInt p.nanoseconds.toInt + (Duration.ofIntUnit p.seconds .seconds).inWholeNanoseconds).toInt =
      p.nanoseconds.toInt + p.seconds.toInt * 1000000000 := by
    rw [int64_add_toInt (by omega) (by omega), hns_i, hs_val]
  have h2 : (Int64.ofInt p.nanoseconds.toInt + (Duration.ofIntUnit p.seconds .seconds).inWholeNanoseconds +
      (Duration.ofIntUnit p.minutes .minutes).inWholeNanoseconds).toInt =
      p.nanoseconds.toInt + p.seconds.toInt * 1000000000 + p.minutes.toInt * 60000000000 := by
    rw [int64_add_toInt (by omega) (by omega), h1, hm_val]
  rw [int64_add_toInt (by omega) (by omega), h2, hh_val]
  omega

theorem totalNanosecondsModel_additive_Impl (p q sum : DateTimePeriodModel)
    (hns : sum.nanoseconds.toInt = p.nanoseconds.toInt + q.nanoseconds.toInt)
    (hs : sum.seconds.toInt = p.seconds.toInt + q.seconds.toInt)
    (hm : sum.minutes.toInt = p.minutes.toInt + q.minutes.toInt)
    (hh : sum.hours.toInt = p.hours.toInt + q.hours.toInt)
    (hmp : -(76861433 : Int) ≤ p.minutes.toInt ∧ p.minutes.toInt ≤ 76861433)
    (hhp : -(1281023 : Int) ≤ p.hours.toInt ∧ p.hours.toInt ≤ 1281023)
    (hsump :
      -(2 ^ 63 : Int) ≤
        p.nanoseconds.toInt + 1000000000 * (p.seconds.toInt + 60 * p.minutes.toInt + 3600 * p.hours.toInt) ∧
      p.nanoseconds.toInt + 1000000000 * (p.seconds.toInt + 60 * p.minutes.toInt + 3600 * p.hours.toInt) <
        (2 ^ 63 : Int))
    (hmq : -(76861433 : Int) ≤ q.minutes.toInt ∧ q.minutes.toInt ≤ 76861433)
    (hhq : -(1281023 : Int) ≤ q.hours.toInt ∧ q.hours.toInt ≤ 1281023)
    (hsumq :
      -(2 ^ 63 : Int) ≤
        q.nanoseconds.toInt + 1000000000 * (q.seconds.toInt + 60 * q.minutes.toInt + 3600 * q.hours.toInt) ∧
      q.nanoseconds.toInt + 1000000000 * (q.seconds.toInt + 60 * q.minutes.toInt + 3600 * q.hours.toInt) <
        (2 ^ 63 : Int))
    (hmsum : -(76861433 : Int) ≤ sum.minutes.toInt ∧ sum.minutes.toInt ≤ 76861433)
    (hhsum : -(1281023 : Int) ≤ sum.hours.toInt ∧ sum.hours.toInt ≤ 1281023)
    (hsumsum :
      -(2 ^ 63 : Int) ≤
        sum.nanoseconds.toInt +
          1000000000 * (sum.seconds.toInt + 60 * sum.minutes.toInt + 3600 * sum.hours.toInt) ∧
      sum.nanoseconds.toInt +
          1000000000 * (sum.seconds.toInt + 60 * sum.minutes.toInt + 3600 * sum.hours.toInt) <
        (2 ^ 63 : Int)) :
    (totalNanosecondsModel sum).toInt =
      (totalNanosecondsModel p).toInt + (totalNanosecondsModel q).toInt := by
  rw [totalNanosecondsModel_exact_bounded_Impl p hmp hhp hsump]
  rw [totalNanosecondsModel_exact_bounded_Impl q hmq hhq hsumq]
  rw [totalNanosecondsModel_exact_bounded_Impl sum hmsum hhsum hsumsum]
  rw [hns, hs, hm, hh]
  omega

/-! ### Euclidean Truncation Toward Zero for `dateComponentInWholeUnits` and `timeComponentInWholeUnits` -/

private theorem int_tdiv_add_tmod (a b : Int) :
    (a.tdiv b) * b + a.tmod b = a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change (↑(m / n) : Int) * ↑n + ↑(m % n) = ↑m
      rw [← Int.natCast_mul, ← Int.natCast_add, Nat.mul_comm, Nat.div_add_mod]
    | negSucc n =>
      change -(↑(m / (n + 1)) : Int) * Int.negSucc n + ↑(m % (n + 1)) = ↑m
      rw [Int.negSucc_eq, Int.neg_mul_neg, ← Int.natCast_succ n, ← Int.natCast_mul,
        ← Int.natCast_add, Nat.mul_comm, Nat.div_add_mod]
  | negSucc m =>
    cases b with
    | ofNat n =>
      change -(↑((m + 1) / n) : Int) * ↑n + -(↑((m + 1) % n) : Int) = Int.negSucc m
      rw [Int.neg_mul, ← Int.natCast_mul, Int.negSucc_eq]
      have h := Nat.div_add_mod (m + 1) n
      rw [Nat.mul_comm] at h
      omega
    | negSucc n =>
      change (↑((m + 1) / (n + 1)) : Int) * Int.negSucc n + -(↑((m + 1) % (n + 1)) : Int) = Int.negSucc m
      rw [Int.negSucc_eq, Int.mul_neg, ← Int.natCast_succ n, ← Int.natCast_mul, Int.negSucc_eq]
      have h := Nat.div_add_mod (m + 1) (n + 1)
      rw [Nat.mul_comm] at h
      rw [Nat.succ_eq_add_one]
      omega

private theorem int_tdiv_nonpos_of_nonpos {a b : Int} (ha : a ≤ 0) (hb : 0 ≤ b) :
    a.tdiv b ≤ 0 := by
  cases a with
  | ofNat m =>
    cases m with
    | zero =>
      cases b with
      | ofNat n => simp [Int.tdiv]
      | negSucc n => cases hb
    | succ k => cases ha
  | negSucc m =>
    cases b with
    | ofNat n =>
      change -(↑((m + 1) / n) : Int) ≤ 0
      have h0 : (0 : Int) ≤ ↑((m + 1) / n) := Int.natCast_nonneg _
      omega
    | negSucc n => cases hb

private theorem int_tmod_nonneg_of_nonneg {a b : Int} (ha : 0 ≤ a) :
    0 ≤ a.tmod b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => change (0 : Int) ≤ ↑(m % n); exact Int.natCast_nonneg _
    | negSucc n => change (0 : Int) ≤ ↑(m % (n + 1)); exact Int.natCast_nonneg _
  | negSucc m => cases ha

private theorem int_tmod_nonpos_of_nonpos {a b : Int} (ha : a ≤ 0) :
    a.tmod b ≤ 0 := by
  cases a with
  | ofNat m =>
    cases m with
    | zero => cases b <;> simp [Int.tmod]
    | succ k => cases ha
  | negSucc m =>
    cases b with
    | ofNat n =>
      change -(↑((m + 1) % n) : Int) ≤ 0
      have h0 : (0 : Int) ≤ ↑((m + 1) % n) := Int.natCast_nonneg _
      omega
    | negSucc n =>
      change -(↑((m + 1) % (n + 1)) : Int) ≤ 0
      have h0 : (0 : Int) ≤ ↑((m + 1) % (n + 1)) := Int.natCast_nonneg _
      omega

private theorem int_tmod_natAbs_lt {a b : Int} (hb : 0 < b) :
    (a.tmod b).natAbs < b.natAbs := by
  cases b with
  | ofNat n =>
    have hn : 0 < n := Int.ofNat_lt.mp hb
    cases a with
    | ofNat m =>
      change (Int.ofNat (m % n)).natAbs < (Int.ofNat n).natAbs
      exact Nat.mod_lt m hn
    | negSucc m =>
      change (-Int.ofNat ((m + 1) % n)).natAbs < (Int.ofNat n).natAbs
      simp only [Int.natAbs_neg]
      exact Nat.mod_lt (m + 1) hn
  | negSucc n => cases hb

private theorem int32_sdiv_toInt_of_pos (a b : Int32) (hb : 0 < b.toInt) :
    (jvmI32Div a b).toInt = a.toInt.tdiv b.toInt := by
  have ha := int32_bounds a
  have hbb := int32_bounds b
  have hq : -(2 ^ 31 : Int) ≤ a.toInt.tdiv b.toInt ∧ a.toInt.tdiv b.toInt < (2 ^ 31 : Int) := by
    cases ha_eq : a.toInt with
    | ofNat m =>
      rw [ha_eq] at ha
      cases hb_eq : b.toInt with
      | ofNat n =>
        change -(2 ^ 31 : Int) ≤ ↑(m / n) ∧ (↑(m / n) : Int) < (2 ^ 31 : Int)
        have hm_lt : (m : Int) < 2 ^ 31 := ha.2
        have hdiv : (↑(m / n) : Int) ≤ (m : Int) := Int.ofNat_le.mpr (Nat.div_le_self m n)
        have h0 : (0 : Int) ≤ ↑(m / n) := Int.natCast_nonneg _
        omega
      | negSucc n => rw [hb_eq] at hb; cases hb
    | negSucc m =>
      rw [ha_eq] at ha
      cases hb_eq : b.toInt with
      | ofNat n =>
        change -(2 ^ 31 : Int) ≤ -(↑((m + 1) / n) : Int) ∧ -(↑((m + 1) / n) : Int) < (2 ^ 31 : Int)
        have hm_ge : -(2 ^ 31 : Int) ≤ -((m + 1 : Nat) : Int) := by
          have := ha.1; rw [Int.negSucc_eq] at this; exact this
        have hdiv : (↑((m + 1) / n) : Int) ≤ ↑(m + 1) := Int.ofNat_le.mpr (Nat.div_le_self (m + 1) n)
        have h0 : (0 : Int) ≤ ↑((m + 1) / n) := Int.natCast_nonneg _
        omega
      | negSucc n => rw [hb_eq] at hb; cases hb
  dsimp only [jvmI32Div]
  change (BitVec.ofInt 32 (BitVec.sdiv a.toBitVec b.toBitVec).toInt).toInt = a.toInt.tdiv b.toInt
  rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]
  have hmod1 : (a.toBitVec.toInt.tdiv b.toBitVec.toInt).bmod (2 ^ 32) = a.toInt.tdiv b.toInt := by
    change (a.toInt.tdiv b.toInt).bmod (2 ^ 32) = a.toInt.tdiv b.toInt
    rw [Int.bmod_eq_of_le_mul_two] <;> omega
  rw [hmod1, Int.bmod_eq_of_le_mul_two] <;> omega

private theorem int64_sdiv_toInt_of_pos (a b : Int64) (hb : 0 < b.toInt) :
    (jvmI64Div a b).toInt = a.toInt.tdiv b.toInt := by
  have ha := int64_bounds a
  have hbb := int64_bounds b
  have hq : -(2 ^ 63 : Int) ≤ a.toInt.tdiv b.toInt ∧ a.toInt.tdiv b.toInt < (2 ^ 63 : Int) := by
    cases ha_eq : a.toInt with
    | ofNat m =>
      rw [ha_eq] at ha
      cases hb_eq : b.toInt with
      | ofNat n =>
        change -(2 ^ 63 : Int) ≤ ↑(m / n) ∧ (↑(m / n) : Int) < (2 ^ 63 : Int)
        have hm_lt : (m : Int) < 2 ^ 63 := ha.2
        have hdiv : (↑(m / n) : Int) ≤ (m : Int) := Int.ofNat_le.mpr (Nat.div_le_self m n)
        have h0 : (0 : Int) ≤ ↑(m / n) := Int.natCast_nonneg _
        omega
      | negSucc n => rw [hb_eq] at hb; cases hb
    | negSucc m =>
      rw [ha_eq] at ha
      cases hb_eq : b.toInt with
      | ofNat n =>
        change -(2 ^ 63 : Int) ≤ -(↑((m + 1) / n) : Int) ∧ -(↑((m + 1) / n) : Int) < (2 ^ 63 : Int)
        have hm_ge : -(2 ^ 63 : Int) ≤ -((m + 1 : Nat) : Int) := by
          have := ha.1; rw [Int.negSucc_eq] at this; exact this
        have hdiv : (↑((m + 1) / n) : Int) ≤ ↑(m + 1) := Int.ofNat_le.mpr (Nat.div_le_self (m + 1) n)
        have h0 : (0 : Int) ≤ ↑((m + 1) / n) := Int.natCast_nonneg _
        omega
      | negSucc n => rw [hb_eq] at hb; cases hb
  dsimp only [jvmI64Div]
  change (BitVec.ofInt 64 (BitVec.sdiv a.toBitVec b.toBitVec).toInt).toInt = a.toInt.tdiv b.toInt
  rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]
  have hmod1 : (a.toBitVec.toInt.tdiv b.toBitVec.toInt).bmod (2 ^ 64) = a.toInt.tdiv b.toInt := by
    change (a.toInt.tdiv b.toInt).bmod (2 ^ 64) = a.toInt.tdiv b.toInt
    rw [Int.bmod_eq_of_le_mul_two] <;> omega
  rw [hmod1, Int.bmod_eq_of_le_mul_two] <;> omega

theorem dateComponentInWholeUnitsModel_trap_zero_Impl (p : DateTimePeriodModel) :
    dateComponentInWholeUnitsModel p (.dayBased 0) = none ∧
    dateComponentInWholeUnitsModel p (.monthBased 0) = none :=
  ⟨rfl, rfl⟩

theorem dateComponentInWholeUnitsModel_dayBased_truncation_Impl
    (p : DateTimePeriodModel) (d : Int32) (hd : 0 < d.toInt) :
    ∃ q, dateComponentInWholeUnitsModel p (.dayBased d) = some q ∧
      let r := p.days.toInt - q.toInt * d.toInt
      q.toInt * d.toInt + r = p.days.toInt ∧
      r.natAbs < d.toInt.natAbs ∧
      (0 ≤ p.days.toInt → 0 ≤ q.toInt ∧ 0 ≤ r) ∧
      (p.days.toInt ≤ 0 → q.toInt ≤ 0 ∧ r ≤ 0) ∧
      (p.days = 0 → q = 0) := by
  have hd0 : (d == 0) = false := beq_false_of_ne (fun h => by
    have hz : (0 : Int32).toInt = 0 := rfl
    rw [h, hz] at hd; omega)
  refine ⟨jvmI32Div p.days d, ?_, ?_⟩
  · simp [dateComponentInWholeUnitsModel, hd0]
  · have hq : (jvmI32Div p.days d).toInt = p.days.toInt.tdiv d.toInt :=
      int32_sdiv_toInt_of_pos p.days d hd
    have hrem : p.days.toInt - (jvmI32Div p.days d).toInt * d.toInt = p.days.toInt.tmod d.toInt := by
      have hadd := int_tdiv_add_tmod p.days.toInt d.toInt
      rw [hq]
      omega
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [hrem]
      exact int_tmod_natAbs_lt hd
    · intro hnn
      rw [hrem, hq]
      exact ⟨Int.tdiv_nonneg hnn (by omega), int_tmod_nonneg_of_nonneg hnn⟩
    · intro hnp
      rw [hrem, hq]
      exact ⟨int_tdiv_nonpos_of_nonpos hnp (by omega), int_tmod_nonpos_of_nonpos hnp⟩
    · intro hz
      apply Int32.toBitVec_inj.mp
      apply BitVec.eq_of_toInt_eq
      change (jvmI32Div p.days d).toInt = (0 : Int32).toInt
      rw [hq, hz]
      simp

theorem dateComponentInWholeUnitsModel_monthBased_truncation_Impl
    (p : DateTimePeriodModel) (m : Int32) (hm : 0 < m.toInt) :
    ∃ q, dateComponentInWholeUnitsModel p (.monthBased m) = some q ∧
      let r := p.months.toInt - q.toInt * m.toInt
      q.toInt * m.toInt + r = p.months.toInt ∧
      r.natAbs < m.toInt.natAbs ∧
      (0 ≤ p.months.toInt → 0 ≤ q.toInt ∧ 0 ≤ r) ∧
      (p.months.toInt ≤ 0 → q.toInt ≤ 0 ∧ r ≤ 0) ∧
      (p.months = 0 → q = 0) := by
  have hm0 : (m == 0) = false := beq_false_of_ne (fun h => by
    have hz : (0 : Int32).toInt = 0 := rfl
    rw [h, hz] at hm; omega)
  refine ⟨jvmI32Div p.months m, ?_, ?_⟩
  · simp [dateComponentInWholeUnitsModel, hm0]
  · have hq : (jvmI32Div p.months m).toInt = p.months.toInt.tdiv m.toInt :=
      int32_sdiv_toInt_of_pos p.months m hm
    have hrem : p.months.toInt - (jvmI32Div p.months m).toInt * m.toInt =
        p.months.toInt.tmod m.toInt := by
      have hadd := int_tdiv_add_tmod p.months.toInt m.toInt
      rw [hq]
      omega
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [hrem]
      exact int_tmod_natAbs_lt hm
    · intro hnn
      rw [hrem, hq]
      exact ⟨Int.tdiv_nonneg hnn (by omega), int_tmod_nonneg_of_nonneg hnn⟩
    · intro hnp
      rw [hrem, hq]
      exact ⟨int_tdiv_nonpos_of_nonpos hnp (by omega), int_tmod_nonpos_of_nonpos hnp⟩
    · intro hz
      apply Int32.toBitVec_inj.mp
      apply BitVec.eq_of_toInt_eq
      change (jvmI32Div p.months m).toInt = (0 : Int32).toInt
      rw [hq, hz]
      simp

theorem timeComponentInWholeUnitsModel_trap_zero_Impl (p : DateTimePeriodModel) :
    timeComponentInWholeUnitsModel p ⟨0⟩ = none := rfl

theorem timeComponentInWholeUnitsModel_truncation_Impl
    (p : DateTimePeriodModel) (u : TimeBasedUnit) (hu : 0 < u.nanoseconds.toInt) :
    ∃ q, timeComponentInWholeUnitsModel p u = some q ∧
      let total := (totalNanosecondsModel p).toInt
      let r := total - q.toInt * u.nanoseconds.toInt
      q.toInt * u.nanoseconds.toInt + r = total ∧
      r.natAbs < u.nanoseconds.toInt.natAbs ∧
      (0 ≤ total → 0 ≤ q.toInt ∧ 0 ≤ r) ∧
      (total ≤ 0 → q.toInt ≤ 0 ∧ r ≤ 0) ∧
      (totalNanosecondsModel p = 0 → q = 0) := by
  have hu0 : (u.nanoseconds == 0) = false := beq_false_of_ne (fun h => by
    have hz : (0 : Int64).toInt = 0 := rfl
    rw [h, hz] at hu; omega)
  refine ⟨jvmI64Div (totalNanosecondsModel p) u.nanoseconds, ?_, ?_⟩
  · simp [timeComponentInWholeUnitsModel, hu0]
  · have hq : (jvmI64Div (totalNanosecondsModel p) u.nanoseconds).toInt =
        (totalNanosecondsModel p).toInt.tdiv u.nanoseconds.toInt :=
      int64_sdiv_toInt_of_pos (totalNanosecondsModel p) u.nanoseconds hu
    have hrem : (totalNanosecondsModel p).toInt -
          (jvmI64Div (totalNanosecondsModel p) u.nanoseconds).toInt * u.nanoseconds.toInt =
        (totalNanosecondsModel p).toInt.tmod u.nanoseconds.toInt := by
      have hadd := int_tdiv_add_tmod (totalNanosecondsModel p).toInt u.nanoseconds.toInt
      rw [hq]
      omega
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [hrem]
      exact int_tmod_natAbs_lt hu
    · intro hnn
      rw [hrem, hq]
      exact ⟨Int.tdiv_nonneg hnn (by omega), int_tmod_nonneg_of_nonneg hnn⟩
    · intro hnp
      rw [hrem, hq]
      exact ⟨int_tdiv_nonpos_of_nonpos hnp (by omega), int_tmod_nonpos_of_nonpos hnp⟩
    · intro hz
      apply Int64.toBitVec_inj.mp
      apply BitVec.eq_of_toInt_eq
      change (jvmI64Div (totalNanosecondsModel p) u.nanoseconds).toInt = (0 : Int64).toInt
      rw [hq, hz]
      simp

/-! ### `Duration` & Approximate Duration Formula Consistency and Bounds -/

theorem timeComponentDurationModel_nanoseconds_exact_Impl (p : DateTimePeriodModel)
    (hb : (-4611686018426999999 : Int) ≤ (totalNanosecondsModel p).toInt ∧
      (totalNanosecondsModel p).toInt ≤ 4611686018426999999) :
    (timeComponentDurationModel p).inWholeNanoseconds = totalNanosecondsModel p := by
  dsimp only [timeComponentDurationModel, Duration.ofLongUnit, Duration.ofNanosNormalized]
  simp only [hb, and_self, ↓reduceIte]
  exact duration_ofNanos_inWholeNanoseconds hb.1 hb.2

theorem dateComponentApproximateDurationModel_formula_Impl (p : DateTimePeriodModel) :
    dateComponentApproximateDurationModel p =
      Duration.ofLongUnit
        (Duration.plus (Duration.ofIntUnit p.days .days)
          (Duration.ofDaysFloat ((p.months.toFloat / 12.0 + p.years.toFloat) * 365.2422))).inWholeNanoseconds
        .nanoseconds := rfl

theorem dateComponentApproximateDurationModel_days_only_Impl (p : DateTimePeriodModel)
    (hy : p.years = 0) (hm : p.months = 0)
    (hd : (-53375 : Int) ≤ p.days.toInt ∧ p.days.toInt ≤ 53375) :
    (dateComponentApproximateDurationModel p).inWholeNanoseconds.toInt =
      p.days.toInt * 86400000000000 := by
  have hzeroF : Duration.ofDaysFloat ((p.months.toFloat / 12.0 + p.years.toFloat) * 365.2422) =
      Duration.zero := by
    rw [hy, hm]
    rfl
  have hdayI : (Int64.ofInt p.days.toInt).toInt = p.days.toInt :=
    int64_ofInt_toInt (by omega) (by omega)
  have hdayDur : Duration.ofIntUnit p.days .days =
      Duration.ofNanos (Int64.ofInt (p.days.toInt * 86400000000000)) := by
    dsimp only [Duration.ofIntUnit, Duration.ofLongUnit]
    rw [hdayI]
    simp only [hd, and_self, ↓reduceIte]
  have hdayNs : (Int64.ofInt (p.days.toInt * 86400000000000)).toInt =
      p.days.toInt * 86400000000000 :=
    int64_ofInt_toInt (by omega) (by omega)
  dsimp only [dateComponentApproximateDurationModel]
  rw [hzeroF, hdayDur]
  rw [duration_ofNanos_plus_zero (by rw [hdayNs]; omega) (by rw [hdayNs]; omega)]
  rw [duration_ofNanos_inWholeNanoseconds (by rw [hdayNs]; omega) (by rw [hdayNs]; omega)]
  dsimp only [Duration.ofLongUnit, Duration.ofNanosNormalized]
  simp only [show (-4611686018426999999 : Int) ≤ (Int64.ofInt (p.days.toInt * 86400000000000)).toInt ∧
      (Int64.ofInt (p.days.toInt * 86400000000000)).toInt ≤ 4611686018426999999 from by
    rw [hdayNs]; omega, and_self, ↓reduceIte]
  rw [duration_ofNanos_inWholeNanoseconds (by rw [hdayNs]; omega) (by rw [hdayNs]; omega)]
  exact hdayNs

theorem approximateDurationInMinutesModel_formula_Impl (p : DateTimePeriodModel) :
    approximateDurationInMinutesModel p =
      Jvm.i64ToFloat (approximateDurationModel p).inWholeNanoseconds.toUInt64 / 60000000000.0 := rfl

theorem approximateDurationInMinutesModel_zero_Impl :
    approximateDurationInMinutesModel {} = 0.0 := by
  have h1 : timeComponentDurationModel {} = Duration.zero := rfl
  have h2 : dateComponentApproximateDurationModel {} = Duration.zero := by
    dsimp only [dateComponentApproximateDurationModel]
    have hf : Duration.ofDaysFloat (((0 : Int32).toFloat / 12.0 + (0 : Int32).toFloat) * 365.2422) =
        Duration.zero := rfl
    have hd : Duration.ofIntUnit 0 .days = Duration.zero := rfl
    rw [hf, hd]
    rfl
  dsimp only [approximateDurationInMinutesModel, approximateDurationModel]
  rw [h1, h2]
  rfl

theorem approximateDurationInMinutesModel_ninety_minutes_Impl :
    (approximateDurationInMinutesModel { hours := 1, minutes := 30 }).toBits = (90.0 : Float).toBits ∧
    (approximateDurationInMinutesModel { hours := 1, minutes := 30 } == 90.0) = true := by
  have ht : totalNanosecondsModel { hours := 1, minutes := 30 } = 5400000000000 := by
    dsimp only [totalNanosecondsModel]
    have h1 : Duration.ofIntUnit 0 .seconds = Duration.zero := rfl
    have h2 : Duration.ofIntUnit 30 .minutes = Duration.ofNanos 1800000000000 := by decide +kernel
    have h3 : Duration.ofIntUnit 1 .hours = Duration.ofNanos 3600000000000 := by decide +kernel
    rw [h1, h2, h3]
    decide +kernel
  have htc : timeComponentDurationModel { hours := 1, minutes := 30 } =
      Duration.ofNanos 5400000000000 := by
    dsimp only [timeComponentDurationModel]
    rw [ht]
    decide +kernel
  have hdc : dateComponentApproximateDurationModel { hours := 1, minutes := 30 } = Duration.zero := by
    dsimp only [dateComponentApproximateDurationModel]
    have hf : Duration.ofDaysFloat (((0 : Int32).toFloat / 12.0 + (0 : Int32).toFloat) * 365.2422) =
        Duration.zero := rfl
    have hd : Duration.ofIntUnit 0 .days = Duration.zero := rfl
    rw [hf, hd]
    rfl
  have hns : (approximateDurationModel { hours := 1, minutes := 30 }).inWholeNanoseconds =
      5400000000000 := by
    dsimp only [approximateDurationModel]
    rw [htc, hdc]
    rw [duration_ofNanos_plus_zero (by decide) (by decide)]
    exact duration_ofNanos_inWholeNanoseconds (by decide) (by decide)
  have h1m : (Duration.ofIntUnit 1 .minutes).inWholeNanoseconds = 60000000000 := by decide +kernel
  have hu1 : (5400000000000 : Int64).toUInt64 = 5400000000000 := rfl
  have hu2 : (60000000000 : Int64).toUInt64 = 60000000000 := rfl
  have hf1 : Jvm.i64ToFloat (5400000000000 : UInt64) = 5400000000000.0 := by
    have hs : (5400000000000 : UInt64).toBitVec.slt 0#64 = false := by decide +kernel
    dsimp only [Jvm.i64ToFloat]
    rw [hs]
    rfl
  have hf2 : Jvm.i64ToFloat (60000000000 : UInt64) = 60000000000.0 := by
    have hs : (60000000000 : UInt64).toBitVec.slt 0#64 = false := by decide +kernel
    dsimp only [Jvm.i64ToFloat]
    rw [hs]
    rfl
  dsimp only [approximateDurationInMinutesModel]
  rw [hns, h1m]
  change (Jvm.i64ToFloat (5400000000000 : Int64).toUInt64 /
      Jvm.i64ToFloat (60000000000 : Int64).toUInt64).toBits = (90.0 : Float).toBits ∧
    ((Jvm.i64ToFloat (5400000000000 : Int64).toUInt64 /
      Jvm.i64ToFloat (60000000000 : Int64).toUInt64) == 90.0) = true
  rw [hu1, hu2, hf1, hf2]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem dateComponentApproximateDurationModel_inWholeNanoseconds_bounded_Impl
    (p : DateTimePeriodModel) :
    -(2 ^ 63 : Int) ≤ (dateComponentApproximateDurationModel p).inWholeNanoseconds.toInt ∧
    (dateComponentApproximateDurationModel p).inWholeNanoseconds.toInt < (2 ^ 63 : Int) :=
  int64_bounds (dateComponentApproximateDurationModel p).inWholeNanoseconds

theorem approximateDurationModel_inWholeNanoseconds_bounded_Impl
    (p : DateTimePeriodModel) :
    -(2 ^ 63 : Int) ≤ (approximateDurationModel p).inWholeNanoseconds.toInt ∧
    (approximateDurationModel p).inWholeNanoseconds.toInt < (2 ^ 63 : Int) :=
  int64_bounds (approximateDurationModel p).inWholeNanoseconds

/-! ### `Float.Model` Finiteness, Duration Totality, and Non-NaN Proofs -/

section FloatFiniteness

open Float.Model Float.Model.UnpackedFloat

private def UnpackedBounded (u : UnpackedFloat) (E : Int) : Prop :=
  match u with
  | .zero _ => True
  | .finite _ m e _ => m < 2 ^ 53 ∧ e ≤ E
  | _ => False

private def UnpackedExpLe (u : UnpackedFloat) (E : Int) : Prop :=
  match u with
  | .zero _ => True
  | .finite _ _ e _ => e ≤ E
  | _ => False

private def FloatBounded (f : Float) (E : Int) : Prop :=
  UnpackedBounded f.toModel.unpack E

private theorem unpack_pack_of_bounded {u : UnpackedFloat} {E : Int}
    (hE : -1074 ≤ E) (hE2 : E ≤ 970)
    (hu : UnpackedExpLe u E) :
    UnpackedBounded (UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64 u)) E := by
  have hbias : (Format.binary64.exponentBias : Int) = 1023 := rfl
  have hmb : (Format.binary64.mantissaBitsWithoutImplicit : Int) = 52 := rfl
  have hz0 : (0#11 : BitVec 11).toNat = 0 := rfl
  cases u with
  | notANumber => exact False.elim hu
  | infinity _ => exact False.elim hu
  | zero s =>
    have h0 : UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64 (.zero s)) = .zero s := by
      cases s <;> rfl
    rw [h0]
    trivial
  | finite s m e hm =>
    dsimp only [UnpackedExpLe] at hu
    dsimp only [UnpackedFloat.pack]
    have hlt : ¬ (2 ^ 11 ≤
        (e + ↑Format.binary64.exponentBias + ↑Format.binary64.mantissaBitsWithoutImplicit).toNat + 1) := by
      rw [hbias, hmb]; omega
    simp only [hlt, ↓reduceIte]
    split
    · dsimp only [UnpackedFloat.unpack]
      rw [UnpackedFloat.unpackExponent_packComponents]
      have hne1 : BitVec.ofNat 11
          (e + ↑Format.binary64.exponentBias + ↑Format.binary64.mantissaBitsWithoutImplicit).toNat ≠ -1#11 := by
        intro heq
        have h := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at h
        have h1 : (-1#11).toNat = 2047 := by decide
        rw [h1, hbias, hmb] at h
        omega
      simp only [hne1, ↓reduceIte]
      split
      · rename_i heq0
        split
        · trivial
        · refine ⟨?_, ?_⟩
          · exact Nat.lt_trans (BitVec.isLt _) (by decide)
          · rw [heq0, hz0, hbias, hmb]; omega
      · refine ⟨?_, ?_⟩
        · exact BitVec.isLt _
        · simp only [BitVec.toNat_ofNat, hbias, hmb]
          omega
    · dsimp only [UnpackedFloat.unpack]
      rw [UnpackedFloat.unpackExponent_packComponents]
      have hne1 : (0#11 : BitVec 11) ≠ -1#11 := by decide
      simp only [hne1, ↓reduceIte]
      split
      · trivial
      · refine ⟨?_, ?_⟩
        · exact Nat.lt_trans (BitVec.isLt _) (by decide)
        · rw [hz0, hbias, hmb]; omega

private theorem log2_shiftRight_le (n s : Nat) : (n >>> s).log2 ≤ n.log2 - s := by
  by_cases hs : n >>> s = 0
  · rw [hs]; simp
  · have hn : n ≠ 0 := by intro h; subst h; simp at hs
    have hlt : n < 2 ^ (n.log2 + 1) := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
    have hge : 2 ^ s ≤ n := by
      have : 0 < n >>> s := Nat.pos_of_ne_zero hs
      rw [Nat.shiftRight_eq_div_pow] at this
      exact (Nat.div_pos_iff.mp this).2
    have hsle : s ≤ n.log2 := (Nat.le_log2 hn).mpr hge
    have hsh : n >>> s < 2 ^ (n.log2 - s + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add]
      have : n.log2 - s + 1 + s = n.log2 + 1 := by omega
      rw [this]
      exact hlt
    have := (Nat.log2_lt hs).mpr hsh
    omega

private theorem log2_succ_le (n : Nat) : (n + 1).log2 ≤ n.log2 + 1 := by
  by_cases hn : n = 0
  · subst hn; decide
  · have hlt : n < 2 ^ (n.log2 + 1) := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
    have hlt2 : n + 1 < 2 ^ (n.log2 + 2) := by
      have : 2 ^ (n.log2 + 2) = 2 ^ (n.log2 + 1) + 2 ^ (n.log2 + 1) := by
        rw [Nat.pow_succ]; omega
      have h1 : 1 ≤ 2 ^ (n.log2 + 1) := Nat.one_le_two_pow
      omega
    have := (Nat.log2_lt (by omega)).mpr hlt2
    omega

private theorem roundToNearestEven_le (m : Nat) (acc : Accuracy) :
    Accuracy.roundToNearestEven m acc ≤ m + 1 := by
  cases acc with
  | exact => dsimp [Accuracy.roundToNearestEven]; omega
  | inexact ord =>
    cases ord <;> dsimp [Accuracy.roundToNearestEven] <;> omega

private theorem extendedMantissa_shiftRight_mantissa (em : ExtendedMantissa) (s : Nat) :
    (em >>> s).mantissa = em.mantissa >>> s := by
  change (Nat.repeat ExtendedMantissa.shiftRightOne s em).mantissa = em.mantissa >>> s
  induction s generalizing em with
  | zero => rfl
  | succ k ih =>
    rw [Nat.shiftRight_succ]
    change (ExtendedMantissa.shiftRightOne (Nat.repeat ExtendedMantissa.shiftRightOne k em)).mantissa =
      (em.mantissa >>> k) / 2
    dsimp only [ExtendedMantissa.shiftRightOne]
    rw [ih]

private theorem roundWithAccuracy_bounded (s : Sign) (m : Nat) (e : Int) (acc : Accuracy) (E : Int)
    (he : totalExponent m e ≤ E) (hE : -1000 ≤ E) :
    UnpackedExpLe (roundWithAccuracy Format.binary64 s m e acc) E := by
  dsimp only [roundWithAccuracy, shiftToTargetExponent, shiftToExponent, Format.targetExponent]
  have h1 : totalExponent m e = ↑m.log2 + 1 + e := rfl
  have hmb53 : (Format.binary64.mantissaBits : Int) = 53 := rfl
  have hmin : Format.binary64.minExponent = -1074 := rfl
  let t1 : Int := max (totalExponent m e - ↑Format.binary64.mantissaBits) Format.binary64.minExponent
  let sh1 : Nat := (t1 - e).toNat
  have he1 : e + ↑sh1 ≤ E := by
    have : t1 = max (totalExponent m e - 53) (-1074) := by dsimp only [t1]; rw [hmb53, hmin]
    dsimp only [sh1]; omega
  let em1 : ExtendedMantissa := (ExtendedMantissa.ofMantissaAndAccuracy m acc) >>> sh1
  have hm1_eq : em1.mantissa = m >>> sh1 := by
    dsimp only [em1]
    rw [extendedMantissa_shiftRight_mantissa]
    cases acc with
    | exact => rfl
    | inexact ord => cases ord <;> rfl
  have hm1_log : em1.mantissa.log2 ≤ m.log2 - sh1 := by
    rw [hm1_eq]; exact log2_shiftRight_le m sh1
  have hrm_le : em1.roundedMantissa ≤ em1.mantissa + 1 := by
    dsimp only [ExtendedMantissa.roundedMantissa]
    exact roundToNearestEven_le _ _
  have hrm_log : em1.roundedMantissa.log2 ≤ em1.mantissa.log2 + 1 := by
    by_cases h0 : em1.roundedMantissa = 0
    · rw [h0]; simp
    · have hlt : em1.roundedMantissa < 2 ^ (em1.mantissa.log2 + 2) := by
        have h2 := log2_succ_le em1.mantissa
        have : em1.mantissa + 1 < 2 ^ ((em1.mantissa + 1).log2 + 1) :=
          (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
        have hpow : 2 ^ ((em1.mantissa + 1).log2 + 1) ≤ 2 ^ (em1.mantissa.log2 + 2) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have := (Nat.log2_lt h0).mpr hlt
      omega
  have htot2 : totalExponent em1.roundedMantissa (e + ↑sh1) ≤ E + 1 := by
    dsimp only [totalExponent]
    by_cases hsh : sh1 ≤ m.log2
    · omega
    · have hm0 : m >>> sh1 = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_eq_of_lt
        by_cases hmz : m = 0
        · subst hmz; exact Nat.two_pow_pos sh1
        · have hmlt : m < 2 ^ (m.log2 + 1) := (Nat.log2_lt hmz).mp (Nat.lt_succ_self _)
          have hpow : 2 ^ (m.log2 + 1) ≤ 2 ^ sh1 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      have hem0 : em1.mantissa = 0 := by rw [hm1_eq, hm0]
      have hrm_le1 : em1.roundedMantissa ≤ 1 := by omega
      have hrm_log0 : em1.roundedMantissa.log2 = 0 := by
        have : em1.roundedMantissa = 0 ∨ em1.roundedMantissa = 1 := by omega
        rcases this with h | h <;> rw [h] <;> decide
      omega
  change match (if h : (ExtendedMantissa.ofMantissaAndAccuracy em1.roundedMantissa Accuracy.exact >>>
      (max (totalExponent em1.roundedMantissa (e + ↑sh1) - ↑Format.binary64.mantissaBits) Format.binary64.minExponent -
        (e + ↑sh1)).toNat).mantissa = 0
    then zero s
    else finite s _ (e + ↑sh1 + ↑(max (totalExponent em1.roundedMantissa (e + ↑sh1) - ↑Format.binary64.mantissaBits)
      Format.binary64.minExponent - (e + ↑sh1)).toNat) _) with
    | .zero _ => True | .finite _ _ e' _ => e' ≤ E | _ => False
  by_cases hfin : (ExtendedMantissa.ofMantissaAndAccuracy em1.roundedMantissa Accuracy.exact >>>
      (max (totalExponent em1.roundedMantissa (e + ↑sh1) - ↑Format.binary64.mantissaBits) Format.binary64.minExponent -
        (e + ↑sh1)).toNat).mantissa = 0
  · simp only [hfin, ↓reduceDIte]
  · simp only [hfin, ↓reduceDIte]
    rw [hmb53, hmin]
    omega

private theorem totalExponent_shiftLeft_le (m sh : Nat) (e : Int) :
    totalExponent (m <<< sh) (e - ↑sh) ≤ totalExponent m e := by
  dsimp only [totalExponent]
  by_cases hm : m = 0
  · subst hm; simp; omega
  · have hlt : m < 2 ^ (m.log2 + 1) := (Nat.log2_lt hm).mp (Nat.lt_succ_self _)
    have hlt2 : m <<< sh < 2 ^ (m.log2 + 1 + sh) := by
      rw [Nat.shiftLeft_eq, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos sh)
    have hlog : (m <<< sh).log2 < m.log2 + 1 + sh := by
      by_cases h0 : m <<< sh = 0
      · rw [h0]; simp; omega
      · exact (Nat.log2_lt h0).mpr hlt2
    omega

private theorem round_bounded (s : Sign) (m : Nat) (e : Int) (E : Int)
    (he : totalExponent m e ≤ E) (hE : -1000 ≤ E) :
    UnpackedExpLe (UnpackedFloat.round Format.binary64 s m e) E := by
  dsimp only [UnpackedFloat.round, decreaseExponent]
  apply roundWithAccuracy_bounded
  · exact Int.le_trans (totalExponent_shiftLeft_le m _ e) he
  · exact hE

private theorem int32_toFloat_bounded (x : Int32) : FloatBounded x.toFloat 32 := by
  dsimp only [FloatBounded, Int32.toFloat, Float.Model.ofInt32, Float.Model.unpack, Float.Model.pack]
  apply unpack_pack_of_bounded (by omega) (by omega)
  dsimp only [UnpackedFloat.ofInt32, UnpackedFloat.ofInt, UnpackedFloat.normalize]
  have hb := int32_bounds x
  cases hc : compare x.toInt 0
  · apply round_bounded _ _ _ _ _ (by omega)
    dsimp only [totalExponent]
    have hlt : (-x.toInt).toNat < 2 ^ 32 := by omega
    have hlog : (-x.toInt).toNat.log2 < 32 := by
      by_cases h0 : (-x.toInt).toNat = 0
      · rw [h0]; simp
      · exact (Nat.log2_lt h0).mpr hlt
    omega
  · trivial
  · apply round_bounded _ _ _ _ _ (by omega)
    dsimp only [totalExponent]
    have hlt : x.toInt.toNat < 2 ^ 32 := by omega
    have hlog : x.toInt.toNat.log2 < 32 := by
      by_cases h0 : x.toInt.toNat = 0
      · rw [h0]; simp
      · exact (Nat.log2_lt h0).mpr hlt
    omega

private theorem float_add_bounded {a b : Float} {E : Int} (hE : -1000 ≤ E) (hE2 : E + 56 ≤ 970)
    (ha : FloatBounded a E) (hb : FloatBounded b E) :
    FloatBounded (a + b) (E + 56) := by
  change UnpackedBounded (UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64
    (UnpackedFloat.add Format.binary64 a.toModel.unpack b.toModel.unpack))) (E + 56)
  apply unpack_pack_of_bounded (by omega) hE2
  dsimp only [FloatBounded, UnpackedBounded] at ha hb
  cases hua : a.toModel.unpack with
  | notANumber => rw [hua] at ha; exact False.elim ha
  | infinity _ => rw [hua] at ha; exact False.elim ha
  | zero sa =>
    cases hub : b.toModel.unpack with
    | notANumber => rw [hub] at hb; exact False.elim hb
    | infinity _ => rw [hub] at hb; exact False.elim hb
    | zero sb =>
      dsimp only [UnpackedFloat.add]
      by_cases h : (sa == sb) = true
      · rw [ite_eq_left h]; trivial
      · rw [ite_eq_right h]; trivial
    | finite sb mb eb hmb =>
      rw [hub] at hb
      dsimp only [UnpackedFloat.add, UnpackedExpLe]
      omega
  | finite sa ma ea hma =>
    rw [hua] at ha
    cases hub : b.toModel.unpack with
    | notANumber => rw [hub] at hb; exact False.elim hb
    | infinity _ => rw [hub] at hb; exact False.elim hb
    | zero sb =>
      dsimp only [UnpackedFloat.add, UnpackedExpLe]
      omega
    | finite sb mb eb hmb =>
      rw [hub] at hb
      dsimp only [UnpackedFloat.add, decreaseExponent]
      let eMin := min ea eb
      let sa1 := (ea - eMin).toNat
      let sb1 := (eb - eMin).toNat
      have hma_lt : ma <<< sa1 < 2 ^ (53 + sa1) := by
        rw [Nat.shiftLeft_eq, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right ha.1 (Nat.two_pow_pos sa1)
      have hmb_lt : mb <<< sb1 < 2 ^ (53 + sb1) := by
        rw [Nat.shiftLeft_eq, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right hb.1 (Nat.two_pow_pos sb1)
      let sMax := max sa1 sb1
      have hmax : (sMax : Int) = max ea eb - eMin := by dsimp only [sMax, sa1, sb1, eMin]; omega
      have hsum_abs : (sa.apply ↑(ma <<< sa1) + sb.apply ↑(mb <<< sb1)).natAbs < 2 ^ (54 + sMax) := by
        have hp1 : 2 ^ (53 + sa1) ≤ 2 ^ (53 + sMax) :=
          Nat.pow_le_pow_right (by decide) (by dsimp only [sMax]; omega)
        have hp2 : 2 ^ (53 + sb1) ≤ 2 ^ (53 + sMax) :=
          Nat.pow_le_pow_right (by decide) (by dsimp only [sMax]; omega)
        have hp3 : 2 ^ (54 + sMax) = 2 ^ (53 + sMax) + 2 ^ (53 + sMax) := by
          rw [show 54 + sMax = (53 + sMax) + 1 from by omega, Nat.pow_succ]; omega
        have hsa : (sa.apply ↑(ma <<< sa1)).natAbs = ma <<< sa1 := by
          cases sa <;> dsimp only [Sign.apply]
          · rw [Int.natAbs_neg]; exact Int.natAbs_natCast _
          · exact Int.natAbs_natCast _
        have hsb : (sb.apply ↑(mb <<< sb1)).natAbs = mb <<< sb1 := by
          cases sb <;> dsimp only [Sign.apply]
          · rw [Int.natAbs_neg]; exact Int.natAbs_natCast _
          · exact Int.natAbs_natCast _
        have htri := Int.natAbs_add_le (sa.apply ↑(ma <<< sa1)) (sb.apply ↑(mb <<< sb1))
        omega
      dsimp only [UnpackedFloat.normalize]
      cases hc : compare (sa.apply ↑(ma <<< sa1) + sb.apply ↑(mb <<< sb1)) 0
      · apply round_bounded _ _ _ _ _ (by omega)
        dsimp only [totalExponent]
        have hlt : (-(sa.apply ↑(ma <<< sa1) + sb.apply ↑(mb <<< sb1))).toNat < 2 ^ (54 + sMax) := by omega
        have hlog : (-(sa.apply ↑(ma <<< sa1) + sb.apply ↑(mb <<< sb1))).toNat.log2 < 54 + sMax := by
          by_cases h0 : (-(sa.apply ↑(ma <<< sa1) + sb.apply ↑(mb <<< sb1))).toNat = 0
          · rw [h0]; simp; omega
          · exact (Nat.log2_lt h0).mpr hlt
        change ↑(-(sa.apply ↑(ma <<< sa1) + sb.apply ↑(mb <<< sb1))).toNat.log2 + 1 + eMin ≤ E + 56
        omega
      · trivial
      · apply round_bounded _ _ _ _ _ (by omega)
        dsimp only [totalExponent]
        have hlt : (sa.apply ↑(ma <<< sa1) + sb.apply ↑(mb <<< sb1)).toNat < 2 ^ (54 + sMax) := by omega
        have hlog : (sa.apply ↑(ma <<< sa1) + sb.apply ↑(mb <<< sb1)).toNat.log2 < 54 + sMax := by
          by_cases h0 : (sa.apply ↑(ma <<< sa1) + sb.apply ↑(mb <<< sb1)).toNat = 0
          · rw [h0]; simp; omega
          · exact (Nat.log2_lt h0).mpr hlt
        change ↑(sa.apply ↑(ma <<< sa1) + sb.apply ↑(mb <<< sb1)).toNat.log2 + 1 + eMin ≤ E + 56
        omega

private theorem float_mul_bounded {a b : Float} {Ea Eb : Int} (hE : -1000 ≤ Ea + Eb + 108)
    (hE2 : Ea + Eb + 108 ≤ 970) (ha : FloatBounded a Ea) (hb : FloatBounded b Eb) :
    FloatBounded (a * b) (Ea + Eb + 108) := by
  change UnpackedBounded (UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64
    (UnpackedFloat.mul Format.binary64 a.toModel.unpack b.toModel.unpack))) (Ea + Eb + 108)
  apply unpack_pack_of_bounded (by omega) hE2
  dsimp only [FloatBounded, UnpackedBounded] at ha hb
  cases hua : a.toModel.unpack with
  | notANumber => rw [hua] at ha; exact False.elim ha
  | infinity _ => rw [hua] at ha; exact False.elim ha
  | zero sa =>
    cases hub : b.toModel.unpack with
    | notANumber => rw [hub] at hb; exact False.elim hb
    | infinity _ => rw [hub] at hb; exact False.elim hb
    | zero sb => trivial
    | finite sb mb eb hmb => trivial
  | finite sa ma ea hma =>
    rw [hua] at ha
    cases hub : b.toModel.unpack with
    | notANumber => rw [hub] at hb; exact False.elim hb
    | infinity _ => rw [hub] at hb; exact False.elim hb
    | zero sb => trivial
    | finite sb mb eb hmb =>
      rw [hub] at hb
      dsimp only [UnpackedFloat.mul]
      apply roundWithAccuracy_bounded _ _ _ _ _ _ hE
      dsimp only [totalExponent]
      have hmul : ma * mb < 2 ^ 106 := by
        calc ma * mb < 2 ^ 53 * 2 ^ 53 := Nat.mul_lt_mul'' ha.1 hb.1
        _ = 2 ^ 106 := by decide
      have hlog : (ma * mb).log2 < 106 := by
        by_cases h0 : ma * mb = 0
        · rw [h0]; simp
        · exact (Nat.log2_lt h0).mpr hmul
      omega

private theorem float_div_finite_bounded {a b : Float} {Ea Eb : Int} {sb : Sign} {mb : Nat} {hmb : 0 < mb}
    (hb : b.toModel.unpack = .finite sb mb Eb hmb)
    (hE : -1000 ≤ Ea - Eb + 55) (hE2 : Ea - Eb + 55 ≤ 970)
    (ha : FloatBounded a Ea) :
    FloatBounded (a / b) (Ea - Eb + 55) := by
  change UnpackedBounded (UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64
    (UnpackedFloat.div Format.binary64 a.toModel.unpack b.toModel.unpack))) (Ea - Eb + 55)
  apply unpack_pack_of_bounded (by omega) hE2
  rw [hb]
  dsimp only [FloatBounded, UnpackedBounded] at ha
  cases hua : a.toModel.unpack with
  | notANumber => rw [hua] at ha; exact False.elim ha
  | infinity _ => rw [hua] at ha; exact False.elim ha
  | zero sa => trivial
  | finite sa ma ea hma =>
    rw [hua] at ha
    dsimp only [UnpackedFloat.div, divCore]
    apply roundWithAccuracy_bounded _ _ _ _ _ _ hE
    dsimp only [totalExponent]
    let te := min (ea - Eb) (Format.binary64.targetExponent (totalExponent ma ea - totalExponent mb Eb))
    let sh := (ea - Eb - te).toNat
    have hsh : ea - Eb - te ≥ 0 := by dsimp only [te]; omega
    have hdiv_le : (ma <<< sh) / mb ≤ ma <<< sh := Nat.div_le_self _ _
    have hlt : (ma <<< sh) / mb < 2 ^ (53 + sh) := by
      have : ma <<< sh < 2 ^ (53 + sh) := by
        rw [Nat.shiftLeft_eq, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right ha.1 (Nat.two_pow_pos sh)
      omega
    have hlog : ((ma <<< sh) / mb).log2 < 53 + sh := by
      by_cases h0 : (ma <<< sh) / mb = 0
      · rw [h0]; simp; omega
      · exact (Nat.log2_lt h0).mpr hlt
    change ↑((ma <<< sh) / mb).log2 + 1 + te ≤ Ea - Eb + 55
    dsimp only [sh] at hlog ⊢
    omega

private theorem float_neg_bounded {a : Float} {E : Int} (hE : -1074 ≤ E) (hE2 : E ≤ 970)
    (ha : FloatBounded a E) : FloatBounded (-a) E := by
  change UnpackedBounded (UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64
    a.toModel.unpack.neg)) E
  apply unpack_pack_of_bounded hE hE2
  dsimp only [FloatBounded, UnpackedBounded] at ha
  cases hua : a.toModel.unpack with
  | notANumber => rw [hua] at ha; exact False.elim ha
  | infinity _ => rw [hua] at ha; exact False.elim ha
  | zero _ => trivial
  | finite _ _ _ _ => rw [hua] at ha; exact ha.2

private theorem ofScientific_zero_eq (n : Nat) (hnz : n ≠ 0) :
    UnpackedFloat.ofScientific Format.binary64 n 0 =
      UnpackedFloat.roundWithAccuracy Format.binary64 Sign.positive
        (n * 2 ^ 53) (-53) Accuracy.exact := by
  unfold UnpackedFloat.ofScientific
  rw [dite_eq_right hnz]
  have h1 : ¬ ((0 : Int) > 2 ^ Format.binary64.exponentBits) := by decide
  have h2 : ¬ ((0 : Int) < -(2 ^ Format.binary64.exponentBits + ↑n.log2)) := by
    have : (2 ^ Format.binary64.exponentBits : Int) = 2048 := by decide
    omega
  have h3 : (0 : Int) ≤ 0 := Int.le_refl 0
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  dsimp only [UnpackedFloat.mul]
  have hs : Sign.positive * Sign.positive = Sign.positive := rfl
  have hm : (n <<< Format.binary64.mantissaBits) * 10 ^ (0 : Int).toNat = n * 2 ^ 53 := by
    change (n <<< 53) * 1 = n * 2 ^ 53
    rw [Nat.mul_one, Nat.shiftLeft_eq]
  have he : -(↑Format.binary64.mantissaBits : Int) + 0 = -53 := rfl
  rw [hs, hm, he]

private theorem float_ofNat_bounded {n : Nat} (hn : n < 2 ^ 64) : FloatBounded (Float.ofNat n) 180 := by
  dsimp only [Float.ofNat, OfScientific.ofScientific, Float.ofScientific]
  by_cases hsmall : n < 2 ^ 53 ∧ 0 ≤ 22
  · simp only [hsmall, Bool.false_eq_true, ↓reduceIte]
    have h1 : FloatBounded (Float.exactlyRepresentablePowersOfTen[0]) 0 := by
      have hu : (Float.exactlyRepresentablePowersOfTen[0]).toModel.unpack =
          .finite .positive 4503599627370496 (-52) (by decide) := rfl
      dsimp only [FloatBounded, UnpackedBounded]; rw [hu]; exact ⟨by decide, by omega⟩
    have hn_u : FloatBounded n.toUInt64.toFloat 65 := by
      dsimp only [FloatBounded, UInt64.toFloat, Float.Model.ofUInt64, Float.Model.unpack, Float.Model.pack]
      apply unpack_pack_of_bounded (by omega) (by omega)
      dsimp only [UnpackedFloat.ofUInt64, UnpackedFloat.ofNat, UnpackedFloat.ofInt, UnpackedFloat.normalize]
      cases hc : compare (n.toUInt64.toNat : Int) 0
      · have h0 : (0 : Int) ≤ (n.toUInt64.toNat : Int) := Int.natCast_nonneg _
        have : (n.toUInt64.toNat : Int) < 0 := Int.compare_eq_lt.mp hc
        omega
      · trivial
      · apply round_bounded _ _ _ _ _ (by omega)
        dsimp only [totalExponent]
        rw [Int.toNat_natCast]
        have hlt : n.toUInt64.toNat < 2 ^ 64 := n.toUInt64.toBitVec.isLt
        have hlog : n.toUInt64.toNat.log2 < 64 := by
          by_cases h0 : n.toUInt64.toNat = 0
          · rw [h0]; simp
          · exact (Nat.log2_lt h0).mpr hlt
        omega
    have hmul := float_mul_bounded (by omega) (by omega) hn_u h1
    dsimp only [FloatBounded, UnpackedBounded] at hmul ⊢
    cases hu : (n.toUInt64.toFloat * Float.exactlyRepresentablePowersOfTen[0]).toModel.unpack <;>
      rw [hu] at hmul <;> simp_all <;> omega
  · simp only [hsmall, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    dsimp only [FloatBounded, Float.Model.ofScientific, Float.Model.unpack, Float.Model.pack]
    apply unpack_pack_of_bounded (by omega) (by omega)
    have hnz : n ≠ 0 := by intro h; subst h; exact hsmall ⟨by decide, by decide⟩
    change UnpackedExpLe (UnpackedFloat.ofScientific Format.binary64 n 0) 180
    rw [ofScientific_zero_eq n hnz]
    refine roundWithAccuracy_bounded Sign.positive (n * 2 ^ 53) (-53) Accuracy.exact 180 ?_ (by omega)
    dsimp only [totalExponent]
    have hlt2 : n * 2 ^ 53 < 2 ^ 117 := by
      calc n * 2 ^ 53 < 2 ^ 64 * 2 ^ 53 := Nat.mul_lt_mul_of_pos_right hn (Nat.two_pow_pos 53)
      _ = 2 ^ 117 := by decide
    have hlog : (n * 2 ^ 53).log2 < 117 := by
      by_cases h0 : n * 2 ^ 53 = 0
      · rw [h0]; simp
      · exact (Nat.log2_lt h0).mpr hlt2
    omega

private theorem i64ToFloat_bounded (v : UInt64) : FloatBounded (Jvm.i64ToFloat v) 180 := by
  dsimp only [Jvm.i64ToFloat]
  split
  · exact float_neg_bounded (by omega) (by omega) (float_ofNat_bounded (-v).toBitVec.isLt)
  · exact float_ofNat_bounded v.toBitVec.isLt

private theorem float_isNaN_false_of_bounded {f : Float} {E : Int} (hf : FloatBounded f E) :
    f.isNaN = false := by
  dsimp only [Float.isNaN, Float.Model.isNaN, FloatBounded, UnpackedBounded] at hf ⊢
  cases hu : f.toModel.unpack <;> rw [hu] at hf <;> simp_all [UnpackedFloat.isNaN]

private theorem period_monthsYears_ns_notNaN (m y : Int32) :
    (((m.toFloat / 12.0 + y.toFloat) * 365.2422) * 86400000000000.0).isNaN = false := by
  have hm := int32_toFloat_bounded m
  have hy := int32_toFloat_bounded y
  have h12 : (12.0 : Float).toModel.unpack = .finite .positive 6755399441055744 (-49) (by decide) := rfl
  have h365 : FloatBounded 365.2422 (-44) := by
    have h : (365.2422 : Float).toModel.unpack = .finite .positive 6425408733671798 (-44) (by decide) := rfl
    dsimp only [FloatBounded, UnpackedBounded]; rw [h]; exact ⟨by decide, by omega⟩
  have hns : FloatBounded 86400000000000.0 (-6) := by
    have h : (86400000000000.0 : Float).toModel.unpack = .finite .positive 5529600000000000 (-6) (by decide) := rfl
    dsimp only [FloatBounded, UnpackedBounded]; rw [h]; exact ⟨by decide, by omega⟩
  have hd : FloatBounded (m.toFloat / 12.0) 136 :=
    float_div_finite_bounded h12 (by omega) (by omega) hm
  have hy2 : FloatBounded y.toFloat 136 := by
    dsimp only [FloatBounded, UnpackedBounded] at hy ⊢
    cases hu : y.toFloat.toModel.unpack <;> rw [hu] at hy <;> simp_all <;> omega
  have hsum : FloatBounded (m.toFloat / 12.0 + y.toFloat) 192 :=
    float_add_bounded (by omega) (by omega) hd hy2
  have hdays : FloatBounded ((m.toFloat / 12.0 + y.toFloat) * 365.2422) 256 :=
    float_mul_bounded (by omega) (by omega) hsum h365
  have hns_tot : FloatBounded (((m.toFloat / 12.0 + y.toFloat) * 365.2422) * 86400000000000.0) 358 :=
    float_mul_bounded (by omega) (by omega) hdays hns
  exact float_isNaN_false_of_bounded hns_tot

theorem dateComponentMonthsYears_ofDaysFloat_isSome_Impl (p : DateTimePeriodModel) :
    (Duration.ofDaysFloat? ((p.months.toFloat / 12.0 + p.years.toFloat) * 365.2422)).isSome = true := by
  dsimp only [Duration.ofDaysFloat?]
  rw [period_monthsYears_ns_notNaN p.months p.years]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

theorem approximateDurationInMinutesModel_not_nan_Impl (p : DateTimePeriodModel) :
    (approximateDurationInMinutesModel p).isNaN = false := by
  rw [approximateDurationInMinutesModel_formula_Impl]
  have hnum := i64ToFloat_bounded (approximateDurationModel p).inWholeNanoseconds.toUInt64
  have h60 : (60000000000.0 : Float).toModel.unpack =
      .finite .positive 7864320000000000 (-17) (by decide) := rfl
  have hdiv : FloatBounded
      (Jvm.i64ToFloat (approximateDurationModel p).inWholeNanoseconds.toUInt64 / 60000000000.0) 252 :=
    float_div_finite_bounded h60 (by omega) (by omega) hnum
  exact float_isNaN_false_of_bounded hdiv

end FloatFiniteness

private theorem duration_ofMillis_rawUnits {x : Int64}
    (hlo : -(2 ^ 62 : Int) ≤ x.toInt) (hhi : x.toInt < (2 ^ 62 : Int)) :
    (Duration.ofMillis x).rawUnits = x := by
  dsimp only [Duration.rawUnits, Duration.ofMillis]
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toInt_eq
  have hb : ((x.toUInt64 <<< 1) + 1).toInt64.toBitVec = (x.toBitVec <<< 1) + 1#64 := rfl
  change (Int64.ofInt (((x.toUInt64 <<< 1) + 1).toInt64.toBitVec.sshiftRight 1).toInt).toInt = x.toInt
  rw [hb]
  have hadd_or : (x.toBitVec <<< 1) + 1#64 = (x.toBitVec <<< 1) ||| 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_shiftLeft]
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1]
    have heven : (x.toBitVec.toNat <<< 1) % 2 ^ 64 % 2 = 0 := by
      rw [Nat.shiftLeft_eq]; omega
    have hor : ((x.toBitVec.toNat <<< 1) % 2 ^ 64) ||| 1 = ((x.toBitVec.toNat <<< 1) % 2 ^ 64) + 1 := by
      have : ∀ k : Nat, k % 2 = 0 → (k ||| 1) = k + 1 := by
        intro k hk
        have hbits : ∀ i : Nat, (k ||| 1).testBit i = (k + 1).testBit i := by
          intro i
          cases i with
          | zero => simp [Nat.testBit_zero, hk]; omega
          | succ j =>
            rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
            rw [show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit, Bool.or_false]
            have hdiv : (k + 1) / 2 = k / 2 := by omega
            rw [hdiv]
        exact Nat.eq_of_testBit_eq hbits
      exact this _ heven
    rw [hor]
    have hlt : (x.toBitVec.toNat <<< 1) % 2 ^ 64 + 1 < 2 ^ 64 := by
      have : (x.toBitVec.toNat <<< 1) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
      omega
    exact Nat.mod_eq_of_lt hlt
  rw [hadd_or]
  have hbv : ((x.toBitVec <<< 1) ||| 1#64).sshiftRight 1 = x.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight]
    have hnotle : (!decide (64 ≤ i)) = true := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
    rw [hnotle, Bool.true_and]
    by_cases hlt : 1 + i < 64
    · simp only [hlt, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, decide_true, Bool.true_and]
      have h2 : (!decide (1 + i < 1)) = true := by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
      have h1i : (1#64 : BitVec 64).getLsbD (1 + i) = false := by
        change (1 : Nat).testBit (1 + i) = false
        rw [Nat.add_comm, Nat.testBit_succ]; simp
      rw [h2, Bool.true_and, Nat.add_sub_cancel_left, h1i, Bool.or_false]
    · have hi63 : i = 63 := by omega
      simp only [hlt, ↓reduceIte]
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      simp only [show (64 - 1 : Nat) = 63 from rfl, show (!decide (63 < 1)) = true from rfl,
        show (63 - 1 : Nat) = 62 from rfl]
      have h163 : (1#64 : BitVec 64).getLsbD 63 = false := by decide
      rw [h163, Bool.or_false]
      have hmsb63 : x.toBitVec.getLsbD 63 = x.toBitVec.msb := by
        rw [BitVec.msb_eq_getLsbD_last]
      rw [hi63, hmsb63]
      cases hm : x.toBitVec.msb
      · have hlt262 : x.toBitVec.toNat < 2 ^ 62 := by
          have := BitVec.toInt_eq_toNat_cond x.toBitVec
          have hmsb_f : ¬ (2 ^ 63 ≤ x.toBitVec.toNat) := by
            rw [BitVec.msb_eq_toNat, decide_eq_false_iff_not] at hm; exact hm
          have hxint : x.toBitVec.toInt = ↑x.toBitVec.toNat := by
            rw [this, ite_eq_left (by omega)]
          have hhi' : x.toBitVec.toInt < 2 ^ 62 := hhi
          omega
        change x.toBitVec.toNat.testBit 62 = false
        have hdiv : (x.toBitVec.toNat / 2 ^ 62) % 2 = 0 := by rw [Nat.div_eq_of_lt hlt262]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
        rfl
      · have hge3262 : 3 * 2 ^ 62 ≤ x.toBitVec.toNat ∧ x.toBitVec.toNat < 2 ^ 64 := by
          have := BitVec.toInt_eq_toNat_cond x.toBitVec
          have hmsb_t : 2 ^ 63 ≤ x.toBitVec.toNat := by
            rw [BitVec.msb_eq_toNat, decide_eq_true_eq] at hm; exact hm
          have hlt64 : x.toBitVec.toNat < 2 ^ 64 := x.toBitVec.isLt
          have hxint : x.toBitVec.toInt = ↑x.toBitVec.toNat - 2 ^ 64 := by
            rw [this, ite_eq_right (by omega)]; rfl
          have hlo' : -(2 ^ 62 : Int) ≤ x.toBitVec.toInt := hlo
          omega
        change x.toBitVec.toNat.testBit 62 = true
        have hdiv : (x.toBitVec.toNat / 2 ^ 62) % 2 = 1 := by
          have hd : x.toBitVec.toNat / 2 ^ 62 = 3 := by omega
          rw [hd]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
        rfl
  rw [hbv]
  change (Int64.ofInt x.toInt).toInt = x.toInt
  exact int64_ofInt_toInt (by omega) (by omega)

private theorem duration_plus_isSome_of_finite {a : Duration} (b : Duration)
    (hfin : a.isInNanos = true ∨ (a.rawUnits ≠ Duration.maxMillis ∧ a.rawUnits ≠ -Duration.maxMillis)) :
    (Duration.plus? a b).isSome = true := by
  dsimp only [Duration.plus?]
  by_cases hsame : (a.isInNanos == b.isInNanos) = true
  · rw [ite_eq_left hsame]
    by_cases hn : a.isInNanos = true
    · rw [ite_eq_left hn]; rfl
    · rw [ite_eq_right hn]
      have hne : a.rawUnits ≠ Duration.maxMillis ∧ a.rawUnits ≠ -Duration.maxMillis :=
        hfin.resolve_left hn
      have h1 : (a.rawUnits == Duration.maxMillis) = false := beq_false_of_ne hne.1
      have h2 : (a.rawUnits == -Duration.maxMillis) = false := beq_false_of_ne hne.2
      simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
  · rw [ite_eq_right hsame]
    split <;> rfl

private theorem duration_ofNanosNormalized_finite (ns : Int64) :
    (Duration.ofNanosNormalized ns).isInNanos = true ∨
      ((Duration.ofNanosNormalized ns).rawUnits ≠ Duration.maxMillis ∧
        (Duration.ofNanosNormalized ns).rawUnits ≠ -Duration.maxMillis) := by
  dsimp only [Duration.ofNanosNormalized]
  split
  · exact Or.inl (duration_ofNanos_isInNanos ns)
  · right
    have hns := int64_bounds ns
    have hdiv : (jvmI64Div ns 1000000).toInt = ns.toInt.tdiv 1000000 :=
      int64_sdiv_toInt_of_pos ns 1000000 (by decide)
    have hdiv_bound : -(9223372036854 : Int) ≤ (jvmI64Div ns 1000000).toInt ∧
        (jvmI64Div ns 1000000).toInt ≤ 9223372036854 := by
      rw [hdiv]
      cases hns_eq : ns.toInt with
      | ofNat m =>
        have hlt : (m : Int) < 2 ^ 63 := by have := hns.2; rw [hns_eq] at this; exact this
        change -(9223372036854 : Int) ≤ ↑(m / 1000000) ∧ (↑(m / 1000000) : Int) ≤ 9223372036854
        omega
      | negSucc m =>
        have hns1 : -(2 ^ 63 : Int) ≤ -(↑(m + 1) : Int) := by
          have := hns.1; rw [hns_eq, Int.negSucc_eq] at this; exact this
        change -(9223372036854 : Int) ≤ -(↑((m + 1) / 1000000) : Int) ∧
          -(↑((m + 1) / 1000000) : Int) ≤ 9223372036854
        omega
    rw [duration_ofMillis_rawUnits (by omega) (by omega)]
    have hmax : Duration.maxMillis.toInt = 4611686018427387903 := rfl
    have hneg : (-Duration.maxMillis).toInt = -4611686018427387903 := rfl
    constructor
    · intro h; rw [h, hmax] at hdiv_bound; omega
    · intro h; rw [h, hneg] at hdiv_bound; omega

theorem dateComponentDuration_plus_isSome_Impl (p : DateTimePeriodModel) (b : Duration) :
    (Duration.plus? (Duration.ofIntUnit p.days .days) b).isSome = true := by
  apply duration_plus_isSome_of_finite b
  have hd := int32_bounds p.days
  have hdi : (Int64.ofInt p.days.toInt).toInt = p.days.toInt := int64_ofInt_toInt (by omega) (by omega)
  dsimp only [Duration.ofIntUnit, Duration.ofLongUnit]
  rw [hdi]
  split
  · exact Or.inl (duration_ofNanos_isInNanos _)
  · right
    have hnotgt : ¬ (p.days.toInt > 53375995583) := by omega
    have hnotlt : ¬ (p.days.toInt < -53375995583) := by omega
    simp only [hnotgt, hnotlt, ↓reduceIte]
    have hms_toInt : (Int64.ofInt (p.days.toInt * 86400000)).toInt = p.days.toInt * 86400000 :=
      int64_ofInt_toInt (by omega) (by omega)
    have hmax : Duration.maxMillis.toInt = 4611686018427387903 := rfl
    have hneg : (-Duration.maxMillis).toInt = -4611686018427387903 := rfl
    have hclamp : clampI64 (Int64.ofInt (p.days.toInt * 86400000)) (-Duration.maxMillis) Duration.maxMillis =
        Int64.ofInt (p.days.toInt * 86400000) := by
      dsimp only [clampI64]
      rw [hms_toInt, hmax, hneg]
      simp only [show ¬ (p.days.toInt * 86400000 < -4611686018427387903) from by omega,
        show ¬ (4611686018427387903 < p.days.toInt * 86400000) from by omega, ↓reduceIte]
    rw [hclamp, duration_ofMillis_rawUnits (by omega) (by omega)]
    constructor
    · intro h; have := congrArg Int64.toInt h; rw [hms_toInt, hmax] at this; omega
    · intro h; have := congrArg Int64.toInt h; rw [hms_toInt, hneg] at this; omega

theorem approximateDuration_plus_isSome_Impl (p : DateTimePeriodModel) :
    (Duration.plus? (timeComponentDurationModel p) (dateComponentApproximateDurationModel p)).isSome = true :=
  duration_plus_isSome_of_finite _ (duration_ofNanosNormalized_finite (totalNanosecondsModel p))

/-! ### Universal Theorems for `approximateDurationInMinutesModel`, `periodUntilWithUnitModel`, and Progressive Units -/

theorem approximateDurationInMinutesModel_time_only_Impl (p : DateTimePeriodModel)
    (hy : p.years = 0) (hm : p.months = 0) (hd : p.days = 0)
    (hb : (-4611686018426999999 : Int) ≤ (totalNanosecondsModel p).toInt ∧
      (totalNanosecondsModel p).toInt ≤ 4611686018426999999) :
    approximateDurationInMinutesModel p =
      Jvm.i64ToFloat (totalNanosecondsModel p).toUInt64 / 60000000000.0 := by
  have hdc : dateComponentApproximateDurationModel p = Duration.zero := by
    dsimp only [dateComponentApproximateDurationModel]
    rw [hy, hm, hd]
    have hf : Duration.ofDaysFloat (((0 : Int32).toFloat / 12.0 + (0 : Int32).toFloat) * 365.2422) =
        Duration.zero := rfl
    have hday : Duration.ofIntUnit 0 .days = Duration.zero := rfl
    rw [hf, hday]
    rfl
  have htc : timeComponentDurationModel p = Duration.ofNanos (totalNanosecondsModel p) := by
    dsimp only [timeComponentDurationModel, Duration.ofLongUnit, Duration.ofNanosNormalized]
    simp only [hb, and_self, ↓reduceIte]
  rw [approximateDurationInMinutesModel_formula_Impl]
  dsimp only [approximateDurationModel]
  rw [htc, hdc, duration_ofNanos_plus_zero hb.1 hb.2, duration_ofNanos_inWholeNanoseconds hb.1 hb.2]

theorem approximateDurationInMinutesModel_exact_bounded_Impl (p : DateTimePeriodModel)
    (hy : p.years = 0) (hm : p.months = 0)
    (hd : (-53375 : Int) ≤ p.days.toInt ∧ p.days.toInt ≤ 53375)
    (hmin : -(76861433 : Int) ≤ p.minutes.toInt ∧ p.minutes.toInt ≤ 76861433)
    (hh : -(1281023 : Int) ≤ p.hours.toInt ∧ p.hours.toInt ≤ 1281023)
    (htime :
      (-4611686018426999999 : Int) ≤
        p.nanoseconds.toInt + 1000000000 * (p.seconds.toInt + 60 * p.minutes.toInt + 3600 * p.hours.toInt) ∧
      p.nanoseconds.toInt + 1000000000 * (p.seconds.toInt + 60 * p.minutes.toInt + 3600 * p.hours.toInt) ≤
        4611686018426999999)
    (htot :
      (-4611686018426999999 : Int) ≤
        p.nanoseconds.toInt + 1000000000 * (p.seconds.toInt + 60 * p.minutes.toInt + 3600 * p.hours.toInt) +
          p.days.toInt * 86400000000000 ∧
      p.nanoseconds.toInt + 1000000000 * (p.seconds.toInt + 60 * p.minutes.toInt + 3600 * p.hours.toInt) +
          p.days.toInt * 86400000000000 ≤
        4611686018426999999) :
    (approximateDurationModel p).inWholeNanoseconds.toInt =
        p.nanoseconds.toInt + 1000000000 * (p.seconds.toInt + 60 * p.minutes.toInt + 3600 * p.hours.toInt) +
          p.days.toInt * 86400000000000 ∧
      approximateDurationInMinutesModel p =
        Jvm.i64ToFloat (Int64.ofInt
          (p.nanoseconds.toInt + 1000000000 * (p.seconds.toInt + 60 * p.minutes.toInt + 3600 * p.hours.toInt) +
            p.days.toInt * 86400000000000)).toUInt64 / 60000000000.0 := by
  have htn : (totalNanosecondsModel p).toInt =
      p.nanoseconds.toInt + 1000000000 * (p.seconds.toInt + 60 * p.minutes.toInt + 3600 * p.hours.toInt) :=
    totalNanosecondsModel_exact_bounded_Impl p hmin hh ⟨by omega, by omega⟩
  have htc : timeComponentDurationModel p = Duration.ofNanos (totalNanosecondsModel p) := by
    dsimp only [timeComponentDurationModel, Duration.ofLongUnit, Duration.ofNanosNormalized]
    rw [htn]
    simp only [htime, and_self, ↓reduceIte]
  have hdc_ns : (dateComponentApproximateDurationModel p).inWholeNanoseconds.toInt =
      p.days.toInt * 86400000000000 :=
    dateComponentApproximateDurationModel_days_only_Impl p hy hm hd
  have hdc : dateComponentApproximateDurationModel p =
      Duration.ofNanos (Int64.ofInt (p.days.toInt * 86400000000000)) := by
    have hzeroF : Duration.ofDaysFloat ((p.months.toFloat / 12.0 + p.years.toFloat) * 365.2422) =
        Duration.zero := by rw [hy, hm]; rfl
    have hdayI : (Int64.ofInt p.days.toInt).toInt = p.days.toInt :=
      int64_ofInt_toInt (by omega) (by omega)
    have hdayDur : Duration.ofIntUnit p.days .days =
        Duration.ofNanos (Int64.ofInt (p.days.toInt * 86400000000000)) := by
      dsimp only [Duration.ofIntUnit, Duration.ofLongUnit]
      rw [hdayI]
      simp only [hd, and_self, ↓reduceIte]
    have hdayNs : (Int64.ofInt (p.days.toInt * 86400000000000)).toInt =
        p.days.toInt * 86400000000000 :=
      int64_ofInt_toInt (by omega) (by omega)
    dsimp only [dateComponentApproximateDurationModel]
    rw [hzeroF, hdayDur, duration_ofNanos_plus_zero (by rw [hdayNs]; omega) (by rw [hdayNs]; omega),
      duration_ofNanos_inWholeNanoseconds (by rw [hdayNs]; omega) (by rw [hdayNs]; omega)]
    dsimp only [Duration.ofLongUnit, Duration.ofNanosNormalized]
    rw [hdayNs]
    simp only [show (-4611686018426999999 : Int) ≤ p.days.toInt * 86400000000000 ∧
      p.days.toInt * 86400000000000 ≤ 4611686018426999999 from by omega, and_self, ↓reduceIte]
  have hdayNs : (Int64.ofInt (p.days.toInt * 86400000000000)).toInt = p.days.toInt * 86400000000000 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hsum_toInt : (totalNanosecondsModel p + Int64.ofInt (p.days.toInt * 86400000000000)).toInt =
      p.nanoseconds.toInt + 1000000000 * (p.seconds.toInt + 60 * p.minutes.toInt + 3600 * p.hours.toInt) +
        p.days.toInt * 86400000000000 := by
    rw [int64_add_toInt (by omega) (by omega), htn, hdayNs]
  have happrox_ns : (approximateDurationModel p).inWholeNanoseconds =
      totalNanosecondsModel p + Int64.ofInt (p.days.toInt * 86400000000000) := by
    dsimp only [approximateDurationModel, Duration.plus, Duration.plus?]
    rw [htc, hdc, duration_ofNanos_isInNanos, duration_ofNanos_isInNanos,
      duration_ofNanos_rawUnits (by omega) (by omega), duration_ofNanos_rawUnits (by omega) (by omega)]
    simp only [beq_self_eq_true, ↓reduceIte, Option.getD_some, Duration.ofNanosNormalized]
    rw [hsum_toInt]
    simp only [htot, and_self, ↓reduceIte]
    exact duration_ofNanos_inWholeNanoseconds (by rw [hsum_toInt]; omega) (by rw [hsum_toInt]; omega)
  refine ⟨by rw [happrox_ns, hsum_toInt], ?_⟩
  rw [approximateDurationInMinutesModel_formula_Impl, happrox_ns]
  have heq_i64 : totalNanosecondsModel p + Int64.ofInt (p.days.toInt * 86400000000000) =
      Int64.ofInt (p.nanoseconds.toInt +
        1000000000 * (p.seconds.toInt + 60 * p.minutes.toInt + 3600 * p.hours.toInt) +
        p.days.toInt * 86400000000000) :=
    int64_ofInt_eq_of_toInt hsum_toInt
  rw [heq_i64]

private theorem int32_ofInt_toInt {n : Int}
    (hlo : -(2 ^ 31 : Int) ≤ n) (hhi : n < (2 ^ 31 : Int)) :
    (Int32.ofInt n).toInt = n := by
  change (BitVec.ofInt 32 n).toInt = n
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two] <;> omega

private theorem int64_mul_toInt {a b : Int64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt * b.toInt) (hhi : a.toInt * b.toInt < (2 ^ 63 : Int)) :
    (a * b).toInt = a.toInt * b.toInt := by
  change (a.toBitVec * b.toBitVec).toInt = a.toBitVec.toInt * b.toBitVec.toInt
  have hlo' : -(2 ^ 63 : Int) ≤ a.toBitVec.toInt * b.toBitVec.toInt := hlo
  have hhi' : a.toBitVec.toInt * b.toBitVec.toInt < (2 ^ 63 : Int) := hhi
  rw [BitVec.toInt_mul, Int.bmod_eq_of_le_mul_two] <;> omega

private theorem int_tdiv_mul_cancel {a b : Int} (hb : 0 < b) :
    (b * a).tdiv b = a := by
  have h := int_tdiv_add_tmod (b * a) b
  have hrem := int_tmod_natAbs_lt (a := b * a) hb
  have hmod0 : (b * a).tmod b = 0 := by
    cases b with
    | ofNat n =>
      have hn : 0 < n := Int.ofNat_lt.mp hb
      cases a with
      | ofNat m =>
        change ↑((n * m) % n) = (0 : Int)
        rw [Nat.mul_mod_right]; rfl
      | negSucc m =>
        have hmul : (Int.ofNat n) * (Int.negSucc m) = -Int.ofNat (n * (m + 1)) := by
          rw [Int.negSucc_eq, Int.mul_neg]; rfl
        rw [hmul]
        cases hnm : n * (m + 1) with
        | zero =>
          have hpos : 0 < n * (m + 1) := Nat.mul_pos hn (Nat.succ_pos m)
          omega
        | succ k =>
          change -(↑((k + 1) % n) : Int) = 0
          rw [← hnm, Nat.mul_mod_right]; rfl
    | negSucc n => cases hb
  rw [hmod0, Int.add_zero] at h
  have hmul_eq : ((b * a).tdiv b) * b = a * b := by rw [h, Int.mul_comm]
  exact Int.eq_of_mul_eq_mul_right (by omega) hmul_eq

theorem periodUntilWithUnitTimeModel_eq_periodUntilWithUnitModel_Impl
    (untilVal : Int64) (u : TimeBasedUnit) :
    periodUntilWithUnitTimeModel untilVal u = periodUntilWithUnitModel untilVal (.timeBased u) := rfl

theorem periodUntilWithUnitModel_timeBased_roundtrip_Impl
    (untilVal : Int64) (u : TimeBasedUnit) (hu : 0 < u.nanoseconds.toInt)
    (hprod : -(4611686018426999999 : Int) ≤ u.nanoseconds.toInt * untilVal.toInt ∧
      u.nanoseconds.toInt * untilVal.toInt ≤ 4611686018426999999) :
    let p := periodUntilWithUnitModel untilVal (.timeBased u)
    p.years = 0 ∧ p.months = 0 ∧ p.days = 0 ∧
      (totalNanosecondsModel p).toInt = u.nanoseconds.toInt * untilVal.toInt ∧
      timeComponentInWholeUnitsModel p u = some untilVal := by
  dsimp only [periodUntilWithUnitModel, DateTimePeriodModel.ofNanoseconds]
  have hmul : (u.nanoseconds * untilVal).toInt = u.nanoseconds.toInt * untilVal.toInt :=
    int64_mul_toInt (by omega) (by omega)
  let total := (u.nanoseconds * untilVal).toInt
  have htot_b : -(4611686018426999999 : Int) ≤ total ∧ total ≤ 4611686018426999999 := by
    dsimp only [total]; rw [hmul]; exact hprod
  let h := total.tdiv 3600000000000
  let rem1 := total.tmod 3600000000000
  let m := rem1.tdiv 60000000000
  let rem2 := rem1.tmod 60000000000
  let s := rem2.tdiv 1000000000
  let n := rem2.tmod 1000000000
  have hrem1_lt : rem1.natAbs < 3600000000000 := int_tmod_natAbs_lt (by decide)
  have hrem2_lt : rem2.natAbs < 60000000000 := int_tmod_natAbs_lt (by decide)
  have hn_lt : n.natAbs < 1000000000 := int_tmod_natAbs_lt (by decide)
  have hd1 := int_tdiv_add_tmod total 3600000000000
  have hd2 := int_tdiv_add_tmod rem1 60000000000
  have hd3 := int_tdiv_add_tmod rem2 1000000000
  have hrem1_nn : 0 ≤ total → 0 ≤ rem1 := int_tmod_nonneg_of_nonneg
  have hrem1_np : total ≤ 0 → rem1 ≤ 0 := int_tmod_nonpos_of_nonpos
  have hh_b : -(1281023 : Int) ≤ h ∧ h ≤ 1281023 := by
    dsimp only [h, rem1] at hd1 hrem1_lt hrem1_nn hrem1_np ⊢; omega
  have hm_b : -(60 : Int) ≤ m ∧ m ≤ 60 := by
    dsimp only [m, rem2] at hd2 hrem2_lt ⊢; omega
  have hs_b : -(60 : Int) ≤ s ∧ s ≤ 60 := by
    dsimp only [s, n] at hd3 hn_lt ⊢; omega
  have hn_b : -(1000000000 : Int) ≤ n ∧ n ≤ 1000000000 := by omega
  have hh_i : (Int32.ofInt h).toInt = h := int32_ofInt_toInt (by omega) (by omega)
  have hm_i : (Int32.ofInt m).toInt = m := int32_ofInt_toInt (by omega) (by omega)
  have hs_i : (Int32.ofInt s).toInt = s := int32_ofInt_toInt (by omega) (by omega)
  have hn_i : (Int32.ofInt n).toInt = n := int32_ofInt_toInt (by omega) (by omega)
  have hsum_eq : n + 1000000000 * (s + 60 * m + 3600 * h) = total := by
    dsimp only [h, m, s, n, rem1, rem2] at hd1 hd2 hd3 ⊢; omega
  have htn : (totalNanosecondsModel
      { hours := Int32.ofInt h, minutes := Int32.ofInt m, seconds := Int32.ofInt s,
        nanoseconds := Int32.ofInt n }).toInt = total := by
    have hex := totalNanosecondsModel_exact_bounded_Impl
      { hours := Int32.ofInt h, minutes := Int32.ofInt m, seconds := Int32.ofInt s,
        nanoseconds := Int32.ofInt n }
      (by dsimp only; rw [hm_i]; omega)
      (by dsimp only; rw [hh_i]; omega)
      (by dsimp only; rw [hn_i, hs_i, hm_i, hh_i, hsum_eq]; omega)
    dsimp only at hex
    rw [hn_i, hs_i, hm_i, hh_i, hsum_eq] at hex
    exact hex
  refine ⟨rfl, rfl, rfl, by rw [htn]; exact hmul, ?_⟩
  have hu0 : (u.nanoseconds == 0) = false := beq_false_of_ne (fun hz => by
    have : (0 : Int64).toInt = 0 := rfl
    rw [hz, this] at hu; omega)
  dsimp only [timeComponentInWholeUnitsModel]
  rw [hu0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toInt_eq
  change (jvmI64Div _ u.nanoseconds).toInt = untilVal.toInt
  rw [int64_sdiv_toInt_of_pos _ u.nanoseconds hu, htn]
  dsimp only [total]
  rw [hmul]
  exact int_tdiv_mul_cancel hu

theorem periodUntilWithUnitModel_dayBased_roundtrip_Impl
    (untilVal : Int64) (d : Int32) (hd : 0 < d.toInt)
    (hprod : -(2 ^ 31 : Int) ≤ d.toInt * untilVal.toInt ∧ d.toInt * untilVal.toInt < (2 ^ 31 : Int)) :
    let p := periodUntilWithUnitModel untilVal (.dateBased (.dayBased d))
    p.years = 0 ∧ p.months = 0 ∧ p.hours = 0 ∧ p.minutes = 0 ∧ p.seconds = 0 ∧ p.nanoseconds = 0 ∧
      p.days.toInt = d.toInt * untilVal.toInt ∧
      dateComponentInWholeUnitsModel p (.dayBased d) = some (Int32.ofInt untilVal.toInt) := by
  dsimp only [periodUntilWithUnitModel, DateTimePeriodModel.ofDays]
  have hd_b := int32_bounds d
  have hdi : (Int64.ofInt d.toInt).toInt = d.toInt := int64_ofInt_toInt (by omega) (by omega)
  have hmul : (Int64.ofInt d.toInt * untilVal).toInt = d.toInt * untilVal.toInt := by
    rw [int64_mul_toInt (by rw [hdi]; omega) (by rw [hdi]; omega), hdi]
  have hdays_toInt : (Int32.ofInt (Int64.ofInt d.toInt * untilVal).toInt).toInt =
      d.toInt * untilVal.toInt := by
    rw [hmul]
    exact int32_ofInt_toInt hprod.1 hprod.2
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hdays_toInt, ?_⟩
  have hd0 : (d == 0) = false := beq_false_of_ne (fun hz => by
    have : (0 : Int32).toInt = 0 := rfl
    rw [hz, this] at hd; omega)
  dsimp only [dateComponentInWholeUnitsModel]
  rw [hd0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply Int32.toBitVec_inj.mp
  apply BitVec.eq_of_toInt_eq
  change (jvmI32Div _ d).toInt = (Int32.ofInt untilVal.toInt).toInt
  rw [int32_sdiv_toInt_of_pos _ d hd, hdays_toInt, int_tdiv_mul_cancel hd]
  have huv : -(2 ^ 31 : Int) ≤ untilVal.toInt ∧ untilVal.toInt < (2 ^ 31 : Int) := by
    have h1 : 1 ≤ d.toInt := by omega
    by_cases hpos : 0 ≤ untilVal.toInt
    · have hle : 1 * untilVal.toInt ≤ d.toInt * untilVal.toInt :=
        Int.mul_le_mul_of_nonneg_right h1 hpos
      omega
    · have hle : 1 * (-untilVal.toInt) ≤ d.toInt * (-untilVal.toInt) :=
        Int.mul_le_mul_of_nonneg_right h1 (by omega)
      rw [Int.mul_neg, Int.mul_neg] at hle
      omega
  exact (int32_ofInt_toInt huv.1 huv.2).symm

theorem periodUntilWithUnitModel_monthBased_normalized_Impl
    (untilVal : Int64) (m : Int32)
    (hprod : -(2 ^ 31 : Int) ≤ m.toInt * untilVal.toInt ∧ m.toInt * untilVal.toInt < (2 ^ 31 : Int)) :
    let p := periodUntilWithUnitModel untilVal (.dateBased (.monthBased m))
    p.days = 0 ∧ p.hours = 0 ∧ p.minutes = 0 ∧ p.seconds = 0 ∧ p.nanoseconds = 0 ∧
      p.years.toInt * 12 + p.months.toInt = m.toInt * untilVal.toInt ∧
      p.months.toInt.natAbs < 12 := by
  dsimp only [periodUntilWithUnitModel, DateTimePeriodModel.ofMonths]
  have hm_b := int32_bounds m
  have hmi : (Int64.ofInt m.toInt).toInt = m.toInt := int64_ofInt_toInt (by omega) (by omega)
  have hmul : (Int64.ofInt m.toInt * untilVal).toInt = m.toInt * untilVal.toInt := by
    rw [int64_mul_toInt (by rw [hmi]; omega) (by rw [hmi]; omega), hmi]
  have htm : (Int32.ofInt (Int64.ofInt m.toInt * untilVal).toInt).toInt = m.toInt * untilVal.toInt := by
    rw [hmul]
    exact int32_ofInt_toInt hprod.1 hprod.2
  have hrem_lt : ((Int32.ofInt (Int64.ofInt m.toInt * untilVal).toInt).toInt.tmod 12).natAbs < 12 :=
    int_tmod_natAbs_lt (by decide)
  have hadd := int_tdiv_add_tmod (Int32.ofInt (Int64.ofInt m.toInt * untilVal).toInt).toInt 12
  have hy_i : (Int32.ofInt ((Int32.ofInt (Int64.ofInt m.toInt * untilVal).toInt).toInt.tdiv 12)).toInt =
      (Int32.ofInt (Int64.ofInt m.toInt * untilVal).toInt).toInt.tdiv 12 :=
    int32_ofInt_toInt (by omega) (by omega)
  have hmo_i : (Int32.ofInt ((Int32.ofInt (Int64.ofInt m.toInt * untilVal).toInt).toInt.tmod 12)).toInt =
      (Int32.ofInt (Int64.ofInt m.toInt * untilVal).toInt).toInt.tmod 12 :=
    int32_ofInt_toInt (by omega) (by omega)
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [hy_i, hmo_i, hadd, htm]
  · rw [hmo_i]; exact hrem_lt

private theorem list_find?_eq_some_iff_split {α : Type} (p : α → Bool) (xs : List α) (a : α) :
    xs.find? p = some a →
      ∃ pre suf, xs = pre ++ a :: suf ∧ (∀ x ∈ pre, p x = false) ∧ p a = true := by
  induction xs with
  | nil => intro h; cases h
  | cons x rest ih =>
    intro h
    dsimp only [List.find?] at h
    cases hpx : p x with
    | true =>
      rw [hpx] at h
      injection h with hxa
      subst hxa
      exact ⟨[], rest, rfl, by simp, hpx⟩
    | false =>
      rw [hpx] at h
      obtain ⟨pre, suf, hsplit, hpre, ha⟩ := ih h
      refine ⟨x :: pre, suf, by simp [hsplit], ?_, ha⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact hpx
      · exact hpre y hy'

private theorem list_find?_eq_none_forall {α : Type} (p : α → Bool) (xs : List α) :
    xs.find? p = none ↔ ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    dsimp only [List.find?]
    cases hpx : p x with
    | true =>
      constructor
      · intro h; cases h
      · intro h; exact absurd (h x List.mem_cons_self) (by simp [hpx])
    | false =>
      rw [ih]
      constructor
      · intro h y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact hpx
        · exact h y hy'
      · intro h y hy
        exact h y (List.mem_cons_of_mem x hy)

theorem periodUntilWithProgressiveUnitsModel_nil_Impl :
    periodUntilWithProgressiveUnitsModel [] = none := rfl

theorem periodUntilWithProgressiveUnitsModel_nonempty_mem_Impl
    (periods : List (DateTimeUnit × DateTimePeriodModel)) (hne : periods ≠ []) :
    ∃ res, periodUntilWithProgressiveUnitsModel periods = some res ∧ res ∈ periods := by
  dsimp only [periodUntilWithProgressiveUnitsModel]
  cases hf : periods.find? isNonZeroProgressiveEntry with
  | some pair =>
    obtain ⟨pre, suf, hsplit, -, -⟩ := list_find?_eq_some_iff_split _ periods pair hf
    exact ⟨pair, rfl, by rw [hsplit]; simp⟩
  | none =>
    cases hl : periods.getLast? with
    | none =>
      exfalso
      cases periods with
      | nil => exact hne rfl
      | cons a t => simp at hl
    | some last =>
      exact ⟨last, rfl, List.mem_of_getLast? hl⟩

theorem periodUntilWithProgressiveUnitsModel_selects_first_nonzero_Impl
    (periods : List (DateTimeUnit × DateTimePeriodModel))
    (res : DateTimeUnit × DateTimePeriodModel)
    (h : periodUntilWithProgressiveUnitsModel periods = some res) :
    (∃ pre suf, periods = pre ++ res :: suf ∧
        (∀ x ∈ pre, isNonZeroProgressiveEntry x = false) ∧ isNonZeroProgressiveEntry res = true) ∨
      ((∀ x ∈ periods, isNonZeroProgressiveEntry x = false) ∧ periods.getLast? = some res) := by
  dsimp only [periodUntilWithProgressiveUnitsModel] at h
  cases hf : periods.find? isNonZeroProgressiveEntry with
  | some pair =>
    rw [hf] at h
    injection h with hpr
    subst hpr
    exact Or.inl (list_find?_eq_some_iff_split _ periods pair hf)
  | none =>
    rw [hf] at h
    exact Or.inr ⟨(list_find?_eq_none_forall _ periods).mp hf, h⟩

theorem periodUntilWithProgressiveUnitsModel_all_zero_last_Impl
    (periods : List (DateTimeUnit × DateTimePeriodModel))
    (hall : ∀ x ∈ periods, isNonZeroProgressiveEntry x = false) :
    periodUntilWithProgressiveUnitsModel periods = periods.getLast? := by
  dsimp only [periodUntilWithProgressiveUnitsModel]
  rw [(list_find?_eq_none_forall _ periods).mpr hall]

theorem periodUntilWithProgressiveUnitsTimeModel_selects_first_nonzero_Impl
    (periods : List (TimeBasedUnit × DateTimePeriodModel))
    (res : TimeBasedUnit × DateTimePeriodModel)
    (h : periodUntilWithProgressiveUnitsTimeModel periods = some res) :
    (∃ pre suf, periods = pre ++ res :: suf ∧
        (∀ x ∈ pre, isNonZeroProgressiveTimeEntry x = false) ∧ isNonZeroProgressiveTimeEntry res = true) ∨
      ((∀ x ∈ periods, isNonZeroProgressiveTimeEntry x = false) ∧ periods.getLast? = some res) := by
  dsimp only [periodUntilWithProgressiveUnitsTimeModel] at h
  cases hf : periods.find? isNonZeroProgressiveTimeEntry with
  | some pair =>
    rw [hf] at h
    injection h with hpr
    subst hpr
    exact Or.inl (list_find?_eq_some_iff_split _ periods pair hf)
  | none =>
    rw [hf] at h
    exact Or.inr ⟨(list_find?_eq_none_forall _ periods).mp hf, h⟩

end TimeUtil.Model

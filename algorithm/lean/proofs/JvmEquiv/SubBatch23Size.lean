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

import JvmBytecode
import proofs.JvmEquiv.Infra
import proofs.JvmEquiv.FlatInfra
import proofs.JvmEquiv.SubBatch23
import proofs.JvmEquiv.SubBatch23d

namespace Algorithm.JvmVerification
open Algorithm.JvmBytecode

private theorem shift_and_63_1 : ((1 : UInt32) &&& 63).toUInt64 = 1 := rfl
private theorem shift_and_63_2 : ((2 : UInt32) &&& 63).toUInt64 = 2 := rfl
private theorem shift_and_63_4 : ((4 : UInt32) &&& 63).toUInt64 = 4 := rfl
private theorem shift_and_63_56 : ((56 : UInt32) &&& 63).toUInt64 = 56 := rfl
private theorem ui64_add_zero (x : UInt64) : x + 0 = x := by bv_normalize
private theorem ui64_zero_add (x : UInt64) : 0 + x = x := by bv_normalize
private theorem u8_6_eq_5 : ((6 : UInt8) = 5) = False := by decide
private theorem u8_7_eq_5 : ((7 : UInt8) = 5) = False := by decide
private theorem u8_7_eq_6 : ((7 : UInt8) = 6) = False := by decide

private def lvl7TailLocs (base : Nat → JvmVal) (arena : Algorithm.FlatHashLifeArena)
    (c_id d_id : UInt32) (acc : UInt64) : Nat → JvmVal :=
  setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal base
    10 (.i32 arena.l4Count))
    11 (.ext (.arenaU64Ref 0 .l4Se)))
    12 (.ext (.arenaU64Ref 0 .l4Sw)))
    13 (.ext (.arenaU64Ref 0 .l4Ne)))
    14 (.ext (.arenaU64Ref 0 .l4Nw)))
    21 (.i32 c_id))
    22 (.i32 d_id))
    33 (.i64 acc)

private theorem lvl7TailLocs_eq {locs : Nat → JvmVal} {arena : Algorithm.FlatHashLifeArena}
    {c_id d_id : UInt32} {acc : UInt64}
    (h10 : locs 10 = .i32 arena.l4Count) (h11 : locs 11 = .ext (.arenaU64Ref 0 .l4Se))
    (h12 : locs 12 = .ext (.arenaU64Ref 0 .l4Sw)) (h13 : locs 13 = .ext (.arenaU64Ref 0 .l4Ne))
    (h14 : locs 14 = .ext (.arenaU64Ref 0 .l4Nw)) (h21 : locs 21 = .i32 c_id)
    (h22 : locs 22 = .i32 d_id) (h33 : locs 33 = .i64 acc) :
    locs = lvl7TailLocs locs arena c_id d_id acc := by
  funext k
  simp only [lvl7TailLocs, setLocal]
  by_cases h33k : k = 33; · subst h33k; simpa using h33
  by_cases h22k : k = 22; · subst h22k; simpa using h22
  by_cases h21k : k = 21; · subst h21k; simpa using h21
  by_cases h14k : k = 14; · subst h14k; simpa using h14
  by_cases h13k : k = 13; · subst h13k; simpa using h13
  by_cases h12k : k = 12; · subst h12k; simpa using h12
  by_cases h11k : k = 11; · subst h11k; simpa using h11
  by_cases h10k : k = 10; · subst h10k; simpa using h10
  simp [h33k, h22k, h21k, h14k, h13k, h12k, h11k, h10k]

set_option maxRecDepth 4000 in
private theorem centeredSubSubnodeSizeCell_lvl7_tail {fuel : Nat} {locs : Nat → JvmVal}
    {arena : Algorithm.FlatHashLifeArena} {c_id d_id : UInt32} {acc : UInt64}
    (hf : 500 ≤ fuel)
    (h10 : locs 10 = .i32 arena.l4Count) (h11 : locs 11 = .ext (.arenaU64Ref 0 .l4Se))
    (h12 : locs 12 = .ext (.arenaU64Ref 0 .l4Sw)) (h13 : locs 13 = .ext (.arenaU64Ref 0 .l4Ne))
    (h14 : locs 14 = .ext (.arenaU64Ref 0 .l4Nw)) (h21 : locs 21 = .i32 c_id)
    (h22 : locs 22 = .i32 d_id) (h33 : locs 33 = .i64 acc)
    (hc31 : c_id.toNat < 2147483648)
    (hcnw : c_id.toNat < arena.l4Nw.size) (hcne : c_id.toNat < arena.l4Ne.size)
    (hcsw : c_id.toNat < arena.l4Sw.size) (hcse : c_id.toNat < arena.l4Se.size)
    (hd31 : d_id.toNat < 2147483648)
    (hdnw : d_id.toNat < arena.l4Nw.size) (hdne : d_id.toNat < arena.l4Ne.size)
    (hdsw : d_id.toNat < arena.l4Sw.size) (hdse : d_id.toNat < arena.l4Se.size) :
    runJvmValFast fuel f_Algorithm_centeredSubSubnodeSizeCell_prog 599
      (f_Algorithm_centeredSubSubnodeSizeCell_prog.drop 599)
      ⟨599, [.i32 (if c_id == arena.l4Count then 0 else if c_id < arena.l4Count then 4294967295 else 1)],
        locs, {}, { arenas := [arena] }⟩ =
      some (.i64 (acc + Algorithm.popLevel4Id arena c_id + Algorithm.popLevel4Id arena d_id)) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [lvl7TailLocs_eq h10 h11 h12 h13 h14 h21 h22 h33]
  unfold lvl7TailLocs
  conv => lhs; arg 4; whnf
  step_flat_tree f_Algorithm_centeredSubSubnodeSizeCell_prog
  all_goals (
    try simp only [getArenaU64, decide_eq_true_eq] at *
    try simp only [Algorithm.popLevel4Id, Algorithm.popcount64,
      shift_and_63_1, shift_and_63_2, shift_and_63_4, shift_and_63_56,
      ite_true, ite_false, ui64_add_zero, UInt64.add_assoc, *])

private def lvl7HeadLocs (base : Nat → JvmVal) (arena : Algorithm.FlatHashLifeArena)
    (a_id b_id c_id d_id : UInt32) : Nat → JvmVal :=
  setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal base
    10 (.i32 arena.l4Count))
    11 (.ext (.arenaU64Ref 0 .l4Se)))
    12 (.ext (.arenaU64Ref 0 .l4Sw)))
    13 (.ext (.arenaU64Ref 0 .l4Ne)))
    14 (.ext (.arenaU64Ref 0 .l4Nw)))
    19 (.i32 a_id))
    20 (.i32 b_id))
    21 (.i32 c_id))
    22 (.i32 d_id)

private theorem lvl7HeadLocs_eq {locs : Nat → JvmVal} {arena : Algorithm.FlatHashLifeArena}
    {a_id b_id c_id d_id : UInt32}
    (h10 : locs 10 = .i32 arena.l4Count) (h11 : locs 11 = .ext (.arenaU64Ref 0 .l4Se))
    (h12 : locs 12 = .ext (.arenaU64Ref 0 .l4Sw)) (h13 : locs 13 = .ext (.arenaU64Ref 0 .l4Ne))
    (h14 : locs 14 = .ext (.arenaU64Ref 0 .l4Nw)) (h19 : locs 19 = .i32 a_id)
    (h20 : locs 20 = .i32 b_id) (h21 : locs 21 = .i32 c_id) (h22 : locs 22 = .i32 d_id) :
    locs = lvl7HeadLocs locs arena a_id b_id c_id d_id := by
  funext k
  simp only [lvl7HeadLocs, setLocal]
  by_cases h22k : k = 22; · subst h22k; simpa using h22
  by_cases h21k : k = 21; · subst h21k; simpa using h21
  by_cases h20k : k = 20; · subst h20k; simpa using h20
  by_cases h19k : k = 19; · subst h19k; simpa using h19
  by_cases h14k : k = 14; · subst h14k; simpa using h14
  by_cases h13k : k = 13; · subst h13k; simpa using h13
  by_cases h12k : k = 12; · subst h12k; simpa using h12
  by_cases h11k : k = 11; · subst h11k; simpa using h11
  by_cases h10k : k = 10; · subst h10k; simpa using h10
  simp [h22k, h21k, h20k, h19k, h14k, h13k, h12k, h11k, h10k]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem centeredSubSubnodeSizeCell_lvl7 {fuel : Nat} {locs : Nat → JvmVal}
    {arena : Algorithm.FlatHashLifeArena} {a_id b_id c_id d_id : UInt32}
    (hf : 1000 ≤ fuel)
    (h10 : locs 10 = .i32 arena.l4Count) (h11 : locs 11 = .ext (.arenaU64Ref 0 .l4Se))
    (h12 : locs 12 = .ext (.arenaU64Ref 0 .l4Sw)) (h13 : locs 13 = .ext (.arenaU64Ref 0 .l4Ne))
    (h14 : locs 14 = .ext (.arenaU64Ref 0 .l4Nw)) (h19 : locs 19 = .i32 a_id)
    (h20 : locs 20 = .i32 b_id) (h21 : locs 21 = .i32 c_id) (h22 : locs 22 = .i32 d_id)
    (ha31 : a_id.toNat < 2147483648)
    (hanw : a_id.toNat < arena.l4Nw.size) (hane : a_id.toNat < arena.l4Ne.size)
    (hasw : a_id.toNat < arena.l4Sw.size) (hase : a_id.toNat < arena.l4Se.size)
    (hb31 : b_id.toNat < 2147483648)
    (hbnw : b_id.toNat < arena.l4Nw.size) (hbne : b_id.toNat < arena.l4Ne.size)
    (hbsw : b_id.toNat < arena.l4Sw.size) (hbse : b_id.toNat < arena.l4Se.size)
    (hc31 : c_id.toNat < 2147483648)
    (hcnw : c_id.toNat < arena.l4Nw.size) (hcne : c_id.toNat < arena.l4Ne.size)
    (hcsw : c_id.toNat < arena.l4Sw.size) (hcse : c_id.toNat < arena.l4Se.size)
    (hd31 : d_id.toNat < 2147483648)
    (hdnw : d_id.toNat < arena.l4Nw.size) (hdne : d_id.toNat < arena.l4Ne.size)
    (hdsw : d_id.toNat < arena.l4Sw.size) (hdse : d_id.toNat < arena.l4Se.size) :
    runJvmValFast fuel f_Algorithm_centeredSubSubnodeSizeCell_prog 128
      (f_Algorithm_centeredSubSubnodeSizeCell_prog.drop 128)
      ⟨128, [.i32 (if a_id == arena.l4Count then 0 else if a_id < arena.l4Count then 4294967295 else 1)],
        locs, {}, { arenas := [arena] }⟩ =
      some (.i64 (Algorithm.popLevel4Id arena a_id + Algorithm.popLevel4Id arena b_id +
        Algorithm.popLevel4Id arena c_id + Algorithm.popLevel4Id arena d_id)) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [lvl7HeadLocs_eq h10 h11 h12 h13 h14 h19 h20 h21 h22]
  unfold lvl7HeadLocs
  conv => lhs; arg 4; whnf
  jvm_step_branch_tail
  refine eq_of_ite_branches ?_ ?_
  all_goals (
    intro hcondA
    try rw [compareUnsigned_slt'] at hcondA
    try simp only [decide_eq_true_eq] at hcondA
    flat_step_blk f_Algorithm_centeredSubSubnodeSizeCell_prog
    refine eq_of_ite_branches ?_ ?_
    all_goals (
      intro hcondB
      try rw [compareUnsigned_slt'] at hcondB
      try simp only [decide_eq_true_eq] at hcondB
      flat_step_nonbranch_chunks
      refine centeredSubSubnodeSizeCell_lvl7_tail ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        hc31 hcnw hcne hcsw hcse hd31 hdnw hdne hdsw hdse
      · simp only [Nat.add_eq, Nat.succ_eq_add_one]; omega
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · simp only [setLocal, getArenaU64, Algorithm.popLevel4Id, Algorithm.popcount64,
          shift_and_63_1, shift_and_63_2, shift_and_63_4, shift_and_63_56,
          ite_true, ite_false, ui64_add_zero, ui64_zero_add, UInt64.add_assoc, hcondA, hcondB]))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem centeredSubSubnodeSizeCell_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId : UInt32)
    (hb : CellGrandchildrenBounds arena nodeId) :
    runJvm 2000 f_Algorithm_centeredSubSubnodeSizeCell_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId)] [arena]) =
      some (.i64 (Algorithm.centeredSubSubnodeSizeCell arena nodeId)) := by
  dsimp only [CellGrandchildrenBounds, CellChildrenBounds, CellIdxBounds, L4IdxBounds] at hb
  rcases hb with ⟨⟨⟨_, _, _, _, _, _, -, -⟩,
    ⟨-, -, -, -, _, -, -⟩, ⟨-, -, -, _, -, -, -⟩,
    ⟨-, -, _, -, -, -, -⟩, ⟨-, _, -, -, -, -, -⟩,
    ⟨_, -, -, -, _, -, -, -⟩, ⟨_, -, -, _, -, -, -, -⟩,
    ⟨_, -, _, -, -, -, -, -⟩, ⟨_, _, -, -, -, -, -, -⟩⟩,
    ⟨_, -, -, -, _, -, -⟩, ⟨_, -, -, _, -, -, -⟩,
    ⟨_, -, _, -, -, -, -⟩, ⟨_, _, -, -, -, -, -⟩,
    ⟨-, -, -, -, _, -, -, -⟩, ⟨-, -, -, _, -, -, -, -⟩,
    ⟨-, -, _, -, -, -, -, -⟩, ⟨-, _, -, -, -, -, -, -⟩,
    ⟨ha31, hanw, hane, hasw, hase, -, -⟩, ⟨hb31, hbnw, hbne, hbsw, hbse, -, -⟩,
    ⟨hc31, hcnw, hcne, hcsw, hcse, -, -⟩, ⟨hd31, hdnw, hdne, hdsw, hdse, -, -⟩,
    ⟨-, -, -, -, -, -, _, -⟩, ⟨-, -, -, -, -, -, _, -⟩,
    ⟨-, -, -, -, -, -, _, -⟩, ⟨-, -, -, -, -, -, _, -⟩⟩
  apply runJvm_of_runJvmValFast0 2000 _ _ _ rfl
  flat_step_blk f_Algorithm_centeredSubSubnodeSizeCell_prog
  refine eq_of_ite_branches ?_ ?_
  · intro hge
    try rw [compareUnsigned_sge'] at hge
    try rw [compareUnsigned_slt'] at hge
    try rw [compareUnsigned_sle'] at hge
    try rw [compareUnsigned_sgt'] at hge
    flat_step_blk f_Algorithm_centeredSubSubnodeSizeCell_prog
    simp only [decide_eq_true_eq] at hge
    simp [Algorithm.centeredSubSubnodeSizeCell, hge]
  · intro hlt
    try rw [compareUnsigned_sge'] at hlt
    try rw [compareUnsigned_slt'] at hlt
    try rw [compareUnsigned_sle'] at hlt
    try rw [compareUnsigned_sgt'] at hlt
    simp only [decide_eq_true_eq] at hlt
    flat_step_blk f_Algorithm_centeredSubSubnodeSizeCell_prog
    refine eq_of_ite_branches ?_ ?_
    · intro h5
      flat_step_blk f_Algorithm_centeredSubSubnodeSizeCell_prog
      simp only [getArenaU64, getArenaU32, getArenaU8,
        u8_sext_beq_five, beq_iff_eq] at *
      simp only [Algorithm.centeredSubSubnodeSizeCell, Algorithm.popcount64,
        centeredSubnodeLevel4_jvm_fold, shift_and_63_1, shift_and_63_2, shift_and_63_4, shift_and_63_56,
        beq_self_eq_true, ite_true, ite_false, hlt, h5]
    · intro h5n
      flat_step_blk f_Algorithm_centeredSubSubnodeSizeCell_prog
      refine eq_of_ite_branches ?_ ?_
      · intro h6
        flat_step_blk f_Algorithm_centeredSubSubnodeSizeCell_prog
        simp only [getArenaU64, getArenaU32, getArenaU8,
          u8_sext_beq_five, u8_sext_beq_six, beq_iff_eq] at *
        simp only [Algorithm.centeredSubSubnodeSizeCell, Algorithm.popcount64,
          shift_and_63_1, shift_and_63_2, shift_and_63_4, shift_and_63_56,
          u8_6_eq_5, beq_self_eq_true, beq_iff_eq, ite_true, ite_false, UInt64.add_assoc, hlt, h6]
      · intro h6n
        flat_step_blk f_Algorithm_centeredSubSubnodeSizeCell_prog
        refine eq_of_ite_branches ?_ ?_
        · intro h7
          flat_step_nonbranch_chunks
          simp only [getArenaU8, u8_sext_beq_five, u8_sext_beq_six, u8_sext_beq_seven, beq_iff_eq] at h5n h6n h7
          conv =>
            rhs
            simp only [Algorithm.centeredSubSubnodeSizeCell, hlt, h7, u8_7_eq_5, u8_7_eq_6,
              beq_self_eq_true, beq_iff_eq, ite_true, ite_false]
          refine centeredSubSubnodeSizeCell_lvl7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            ha31 hanw hane hasw hase hb31 hbnw hbne hbsw hbse
            hc31 hcnw hcne hcsw hcse hd31 hdnw hdne hdsw hdse
          · decide
          all_goals rfl
        · intro h7n
          flat_step_blk f_Algorithm_centeredSubSubnodeSizeCell_prog
          simp only [getArenaU64, getArenaU32, getArenaU8,
            u8_sext_beq_five, u8_sext_beq_six, u8_sext_beq_seven, beq_iff_eq] at *
          simp only [Algorithm.centeredSubSubnodeSizeCell, hlt, h5n, h6n, h7n,
            beq_iff_eq, ite_false, UInt64.add_assoc]

end Algorithm.JvmVerification

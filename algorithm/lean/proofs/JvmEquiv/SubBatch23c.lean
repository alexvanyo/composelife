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

import proofs.JvmEquiv.SubBatch23b

namespace Algorithm.JvmVerification
open Algorithm.JvmBytecode

private theorem shift_and_63_1 : ((1 : UInt32) &&& 63).toUInt64 = 1 := rfl
private theorem shift_and_63_2 : ((2 : UInt32) &&& 63).toUInt64 = 2 := rfl
private theorem shift_and_63_4 : ((4 : UInt32) &&& 63).toUInt64 = 4 := rfl
private theorem shift_and_63_56 : ((56 : UInt32) &&& 63).toUInt64 = 56 := rfl
private theorem ui64_add_zero (x : UInt64) : x + 0 = x := by bv_normalize
private theorem ui64_zero_add (x : UInt64) : 0 + x = x := by bv_normalize
private theorem u8_toUInt32_beq_five (b : UInt8) : (b.toUInt32 == 5) = (b == 5) := by
  revert b; decide

private theorem internLevel4_cellStepRes_eq (a : Algorithm.FlatHashLifeArena) (nw ne sw se : UInt64) :
    (a.internLevel4 nw ne sw se).2.cellStepRes = a.cellStepRes := by
  unfold Algorithm.FlatHashLifeArena.internLevel4; dsimp +zetaHave only
  repeat' (split <;> try rfl)

private theorem copyL4From_cellStepRes_eq (dst src : Algorithm.FlatHashLifeArena) (l4Id : UInt32) (cm : Bool) :
    (dst.copyL4From src l4Id cm).2.cellStepRes = dst.cellStepRes := by
  unfold Algorithm.FlatHashLifeArena.copyL4From; dsimp +zetaHave only
  split
  · rfl
  · split
    · rfl
    · have h1 := internLevel4_cellStepRes_eq dst src.l4Nw[l4Id.toNat]! src.l4Ne[l4Id.toNat]!
        src.l4Sw[l4Id.toNat]! src.l4Se[l4Id.toNat]!
      split
      · exact h1
      · split <;> simp only [Algorithm.FlatHashLifeArena.setRemapL4, Algorithm.FlatHashLifeArena.setL4StepRes] <;>
          exact h1

private theorem setCellStepRes_remapCell_size (a : Algorithm.FlatHashLifeArena) (id v : UInt32) :
    (a.setCellStepRes id v).remapCell.size = a.remapCell.size := rfl

private theorem u32_1_bne_0 : ((1 : UInt32) != 0) = true := rfl

local elab "step_flat_tree_with" prog:ident "using" h:ident : tactic =>
  Lean.Meta.withCanUnfoldPred
    (fun cfg cinfo =>
      if sb23OpaqueConsts.contains cinfo.name then return false
      else Lean.Meta.canUnfoldDefault cfg cinfo) do
  Lean.Elab.Tactic.evalTactic (← `(tactic| flat_step_blk $prog))
  for _ in [:64] do
    let gs ← Lean.Elab.Tactic.getUnsolvedGoals
    if gs.isEmpty then break
    let mut rem : List Lean.MVarId := []
    let mut progressed := false
    for g in gs do
      Lean.Elab.Tactic.setGoals [g]
      let tgt ← Lean.Elab.Tactic.getMainTarget
      if let some (_, lhs, _) := tgt.eq? then
        if lhs.consumeMData.isAppOfArity ``ite 5 then
          Lean.Elab.Tactic.evalTactic (← `(tactic| refine eq_of_ite_branches ?_ ?_))
          let afterSplit ← Lean.Elab.Tactic.getUnsolvedGoals
          for sg in afterSplit do
            Lean.Elab.Tactic.setGoals [sg]
            Lean.Elab.Tactic.evalTactic (← `(tactic| (
              intro hcond
              try simp only [getArenaU32, getArenaU64, getArenaU8, u8_sext_toUInt8,
                u8_sext_beq_zero, u8_sext_beq_five,
                beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
              first
              | exact absurd hcond $h
              | exact False.elim (hcond $h)
              | flat_step_blk $prog)))
            rem := rem ++ (← Lean.Elab.Tactic.getUnsolvedGoals)
          progressed := true
        else
          let inner := sb23UnwrapLhs lhs
          if inner.isAppOfArity ``runJvmValFast 5 || inner.isAppOfArity ``runJvmResFast 5 then
            Lean.Elab.Tactic.evalTactic (← `(tactic| flat_step_blk $prog))
            let afterBlk ← Lean.Elab.Tactic.getUnsolvedGoals
            rem := rem ++ afterBlk
            let changed ← match afterBlk with
              | [g'] => do
                if g' == g then pure false
                else pure ((← g'.getType) != tgt)
              | _ => pure true
            if changed then progressed := true
          else
            rem := rem ++ [g]
      else
        rem := rem ++ [g]
    Lean.Elab.Tactic.setGoals rem
    if !progressed then break

private theorem arenaCopyL4Ok_of_tables {dst src : Algorithm.FlatHashLifeArena}
    (hd4 : arenaL4TableOk dst = true) (hs4 : arenaL4TableOk src = true)
    (hl4_rm : src.l4Count.toNat ≤ dst.remapL4.size) (l4Id : UInt32) :
    arenaCopyL4Ok dst src l4Id = true := by
  unfold arenaCopyL4Ok
  by_cases h0 : l4Id == 0
  · simp [h0]
  · by_cases hge : src.l4Count ≤ l4Id
    · simp [h0, hge]
    · have hlt : l4Id < src.l4Count := UInt32.lt_iff_toNat_lt.mpr (by have : ¬(src.l4Count.toNat ≤ l4Id.toNat) := hge; omega)
      have hidx := arenaL4IdxOk_of_table hs4 hlt
      have hlt_rm : l4Id.toNat < dst.remapL4.size := Nat.lt_of_lt_of_le hlt hl4_rm
      simp [h0, hge, hidx, hlt_rm, hd4]

set_option maxHeartbeats 800000 in
private theorem copyCellTryStep_lvl5_equiv (dst src : Algorithm.FlatHashLifeArena) (cellId : UInt32) (copyMemos : Bool)
    (hok : arenaCopyCellTryStepOk dst src cellId = true)
    (h5 : src.cellLevel[cellId.toNat]! = 5) :
    (runJvmRes 350 f_Algorithm_copyCellTryStep_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, (.ext (.arenaRef 1))), (2, .i32 cellId),
        (3, .i32 (if copyMemos then 1 else 0))] [dst, src])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (Algorithm.copyCellTryStep dst src cellId copyMemos).1,
        [(Algorithm.copyCellTryStep dst src cellId copyMemos).2, src]) := by
  simp only [arenaCopyCellTryStepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hsrc_idx, hcell_rm⟩, hrmC_31⟩, hd4⟩, hdC⟩, hs4⟩, hl4_rm⟩
  simp only [arenaCellIdxOk, Bool.and_eq_true, decide_eq_true_eq] at hsrc_idx
  rcases hsrc_idx with ⟨⟨⟨⟨⟨⟨⟨h31, hnw⟩, hne⟩, hsw⟩, hse⟩, hlv⟩, hpop⟩, hsr⟩
  have h5b : (src.cellLevel[cellId.toNat]! == 5) = true := beq_iff_eq.mpr h5
  generalize hcmU : (if copyMemos then (1 : UInt32) else 0) = cmU32
  have hcm_bne : (cmU32 != 0) = copyMemos := by rw [← hcmU]; cases copyMemos <;> rfl
  apply runJvmRes_map_of_runJvmResFast0 _ 350 _ _ _ rfl
  (conv => rhs; simp only [Algorithm.copyCellTryStep, h5b, ↓reduceIte])
  flat_step_blk_opaque f_Algorithm_copyCellTryStep_prog
  (conv => lhs; rw [ite_eq_right (by dsimp only [getArenaU8]; rw [u8_sext_beq_five, h5]; decide)])
  flat_norm_opaque
  flat_step_blk_opaque f_Algorithm_copyCellTryStep_prog
  have hcl1 := arenaCopyL4Ok_of_tables hd4 hs4 hl4_rm src.cellNw[cellId.toNat]!
  flat_step_through "f_Algorithm_FlatHashLifeArena_copyL4From-BzPDsQc"
  (conv => lhs; simp only [getArenaU32, getArenaU64, getArenaU8, hcm_bne])
  have ht1 := copyL4From_tables hd4 hdC (src := src) (l4Id := src.cellNw[cellId.toNat]!) (cm := copyMemos)
  generalize dst.copyL4From src src.cellNw[cellId.toNat]! copyMemos = p1 at ht1 ⊢; rcases p1 with ⟨nw, d1⟩
  obtain ⟨h4_1, hC_1, hr4_1, hrC_1⟩ := ht1
  have hcl2 := arenaCopyL4Ok_of_tables h4_1 hs4 (by rw [hr4_1]; exact hl4_rm) src.cellNe[cellId.toNat]!
  flat_step_through "f_Algorithm_FlatHashLifeArena_copyL4From-BzPDsQc"
  (conv => lhs; simp only [getArenaU32, getArenaU64, getArenaU8, hcm_bne])
  have ht2 := copyL4From_tables h4_1 hC_1 (src := src) (l4Id := src.cellNe[cellId.toNat]!) (cm := copyMemos)
  generalize d1.copyL4From src src.cellNe[cellId.toNat]! copyMemos = p2 at ht2 ⊢; rcases p2 with ⟨ne, d2⟩
  obtain ⟨h4_2, hC_2, hr4_2, hrC_2⟩ := ht2
  have hcl3 := arenaCopyL4Ok_of_tables h4_2 hs4 (by rw [hr4_2, hr4_1]; exact hl4_rm) src.cellSw[cellId.toNat]!
  flat_step_through "f_Algorithm_FlatHashLifeArena_copyL4From-BzPDsQc"
  (conv => lhs; simp only [getArenaU32, getArenaU64, getArenaU8, hcm_bne])
  have ht3 := copyL4From_tables h4_2 hC_2 (src := src) (l4Id := src.cellSw[cellId.toNat]!) (cm := copyMemos)
  generalize d2.copyL4From src src.cellSw[cellId.toNat]! copyMemos = p3 at ht3 ⊢; rcases p3 with ⟨sw, d3⟩
  obtain ⟨h4_3, hC_3, hr4_3, hrC_3⟩ := ht3
  have hcl4 := arenaCopyL4Ok_of_tables h4_3 hs4 (by rw [hr4_3, hr4_2, hr4_1]; exact hl4_rm) src.cellSe[cellId.toNat]!
  flat_step_through "f_Algorithm_FlatHashLifeArena_copyL4From-BzPDsQc"
  (conv => lhs; simp only [getArenaU32, getArenaU64, getArenaU8, hcm_bne])
  have ht4 := copyL4From_tables h4_3 hC_3 (src := src) (l4Id := src.cellSe[cellId.toNat]!) (cm := copyMemos)
  generalize d3.copyL4From src src.cellSe[cellId.toNat]! copyMemos = p4 at ht4 ⊢; rcases p4 with ⟨se, d4⟩
  obtain ⟨h4_4, hC_4, hr4_4, hrC_4⟩ := ht4
  have hrmC_4 : cellId.toNat < d4.remapCell.size := by rw [hrC_4, hrC_3, hrC_2, hrC_1]; exact hcell_rm
  subst hcmU
  flat_step_blk_opaque f_Algorithm_copyCellTryStep_prog
  by_cases hov4 : d4.overflow = 0
  · have hov4_cond : (d4.overflow.toInt8.toInt32.toUInt32 == 0) = true := by
      rw [u8_sext_beq_zero]; exact beq_iff_eq.mpr hov4
    (conv => lhs; simp only [hov4_cond, ↓reduceIte])
    flat_norm_opaque
    (conv => rhs; simp only [hov4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
    flat_step_blk_opaque f_Algorithm_copyCellTryStep_prog
    (conv => lhs; simp only [show (5 : UInt32).toUInt8 = 5 from rfl])
    have h4_5 := arenaL4TableOk_internCellNode (lvl := 5) (nw := nw) (ne := ne) (sw := sw) (se := se) h4_4
    have hC_5 := arenaCellTableOk_internCellNode (lvl := 5) (nw := nw) (ne := ne) (sw := sw) (se := se) hC_4
    have hr4_5 : (d4.internCellNode 5 nw ne sw se).2.remapL4.size = dst.remapL4.size := by
      rw [(internCellNode_remap_eq d4 5 nw ne sw se).1, hr4_4, hr4_3, hr4_2, hr4_1]
    have hrmC_5 : cellId.toNat < (d4.internCellNode 5 nw ne sw se).2.remapCell.size := by
      rw [(internCellNode_remap_eq d4 5 nw ne sw se).2]; exact hrmC_4
    by_cases hov5 : (d4.internCellNode 5 nw ne sw se).2.overflow = 0
    · obtain ⟨hn31, hnsr⟩ := internCellNode_res_bounds (lvl := 5) (nw := nw) (ne := ne) (sw := sw) (se := se) hC_4 hov5
      generalize d4.internCellNode 5 nw ne sw se = p5 at h4_5 hC_5 hr4_5 hrmC_5 hov5 hn31 hnsr ⊢
      rcases p5 with ⟨newId, d5⟩
      dsimp only at h4_5 hC_5 hr4_5 hrmC_5 hov5 hn31 hnsr
      have hov5_cond : (d5.overflow.toInt8.toInt32.toUInt32 == 0) = true := by
        rw [u8_sext_beq_zero]; exact beq_iff_eq.mpr hov5
      (conv => lhs; simp only [hov5_cond, ↓reduceIte])
      flat_norm_opaque
      (conv => rhs; simp only [hov5, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
      have hcl5 := arenaCopyL4Ok_of_tables h4_5 hs4 (by rw [hr4_5]; exact hl4_rm) src.cellStepRes[cellId.toNat]!
      have ht5m := copyL4From_tables h4_5 hC_5 (src := src) (l4Id := src.cellStepRes[cellId.toNat]!) (cm := true)
      have hsr_5m : newId.toNat < (d5.copyL4From src src.cellStepRes[cellId.toNat]! true).2.cellStepRes.size := by
        rw [copyL4From_cellStepRes_eq]; exact hnsr
      have hrmC_5m : cellId.toNat < (d5.copyL4From src src.cellStepRes[cellId.toNat]! true).2.remapCell.size := by
        rw [ht5m.2.2.2]; exact hrmC_5
      have hrmC_5ms : cellId.toNat <
          ((d5.copyL4From src src.cellStepRes[cellId.toNat]! true).2.setCellStepRes newId
            (d5.copyL4From src src.cellStepRes[cellId.toNat]! true).1).remapCell.size := by
        rw [setCellStepRes_remapCell_size]; exact hrmC_5m
      clear hd4 hdC hs4 hl4_rm h4_1 hC_1 h4_2 hC_2 h4_3 hC_3 h4_4 hC_4 h4_5 hC_5 ht5m hcl1 hcl2 hcl3 hcl4 hcm_bne
      cases copyMemos
      · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        step_flat_tree f_Algorithm_copyCellTryStep_prog
        all_goals close_flat_leaf
      · simp only [Bool.true_and, ite_true]
        step_flat_tree f_Algorithm_copyCellTryStep_prog
        all_goals (try simp only [u32_1_bne_0]; close_flat_leaf)
    · generalize d4.internCellNode 5 nw ne sw se = p5 at hov5 ⊢
      rcases p5 with ⟨newId, d5⟩
      dsimp only at hov5
      have hov5_cond : (d5.overflow.toInt8.toInt32.toUInt32 == 0) = false := by
        rw [u8_sext_beq_zero]; exact beq_false_of_ne hov5
      (conv => lhs; simp only [hov5_cond, Bool.false_eq_true, ↓reduceIte])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_copyCellTryStep_prog
      simp only [bne_iff_ne.mpr hov5, ↓reduceIte, Algorithm.UNCOMPUTED]
  · have hov4_cond : (d4.overflow.toInt8.toInt32.toUInt32 == 0) = false := by
      rw [u8_sext_beq_zero]; exact beq_false_of_ne hov4
    (conv => lhs; simp only [hov4_cond, Bool.false_eq_true, ↓reduceIte])
    flat_norm_opaque
    flat_step_blk_opaque f_Algorithm_copyCellTryStep_prog
    simp only [bne_iff_ne.mpr hov4, ↓reduceIte, Algorithm.UNCOMPUTED]

set_option maxHeartbeats 800000 in
private theorem copyCellTryStep_lvlGt5_equiv (dst src : Algorithm.FlatHashLifeArena) (cellId : UInt32) (copyMemos : Bool)
    (hok : arenaCopyCellTryStepOk dst src cellId = true)
    (h5 : src.cellLevel[cellId.toNat]! ≠ 5) :
    (runJvmRes 350 f_Algorithm_copyCellTryStep_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, (.ext (.arenaRef 1))), (2, .i32 cellId),
        (3, .i32 (if copyMemos then 1 else 0))] [dst, src])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (Algorithm.copyCellTryStep dst src cellId copyMemos).1,
        [(Algorithm.copyCellTryStep dst src cellId copyMemos).2, src]) := by
  simp only [arenaCopyCellTryStepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hsrc_idx, hcell_rm⟩, hrmC_31⟩, hd4⟩, hdC⟩, hs4⟩, hl4_rm⟩
  simp only [arenaCellIdxOk, Bool.and_eq_true, decide_eq_true_eq] at hsrc_idx
  rcases hsrc_idx with ⟨⟨⟨⟨⟨⟨⟨h31, hnw⟩, hne⟩, hsw⟩, hse⟩, hlv⟩, hpop⟩, hsr⟩
  have h5b : (src.cellLevel[cellId.toNat]! == 5) = false := beq_false_of_ne h5
  have hgr_nw := getRemapCell_guard_of_lt31 hrmC_31 src.cellNw[cellId.toNat]!
  have hgr_ne := getRemapCell_guard_of_lt31 hrmC_31 src.cellNe[cellId.toNat]!
  have hgr_sw := getRemapCell_guard_of_lt31 hrmC_31 src.cellSw[cellId.toNat]!
  have hgr_se := getRemapCell_guard_of_lt31 hrmC_31 src.cellSe[cellId.toNat]!
  have hgr_sr := getRemapCell_guard_of_lt31 hrmC_31 src.cellStepRes[cellId.toNat]!
  have hrmC_1 : cellId.toNat < (dst.internCellNode src.cellLevel[cellId.toNat]!
      (Algorithm.getRemapCell dst src.cellNw[cellId.toNat]!)
      (Algorithm.getRemapCell dst src.cellNe[cellId.toNat]!)
      (Algorithm.getRemapCell dst src.cellSw[cellId.toNat]!)
      (Algorithm.getRemapCell dst src.cellSe[cellId.toNat]!)).2.remapCell.size := by
    rw [(internCellNode_remap_eq _ _ _ _ _ _).2]; exact hcell_rm
  have hrmC_1s : cellId.toNat < ((dst.internCellNode src.cellLevel[cellId.toNat]!
      (Algorithm.getRemapCell dst src.cellNw[cellId.toNat]!)
      (Algorithm.getRemapCell dst src.cellNe[cellId.toNat]!)
      (Algorithm.getRemapCell dst src.cellSw[cellId.toNat]!)
      (Algorithm.getRemapCell dst src.cellSe[cellId.toNat]!)).2.setCellStepRes
      (dst.internCellNode src.cellLevel[cellId.toNat]!
        (Algorithm.getRemapCell dst src.cellNw[cellId.toNat]!)
        (Algorithm.getRemapCell dst src.cellNe[cellId.toNat]!)
        (Algorithm.getRemapCell dst src.cellSw[cellId.toNat]!)
        (Algorithm.getRemapCell dst src.cellSe[cellId.toNat]!)).1
      (Algorithm.getRemapCell dst src.cellStepRes[cellId.toNat]!)).remapCell.size := by
    rw [setCellStepRes_remapCell_size]; exact hrmC_1
  by_cases hov1 : (dst.internCellNode src.cellLevel[cellId.toNat]!
        (Algorithm.getRemapCell dst src.cellNw[cellId.toNat]!)
        (Algorithm.getRemapCell dst src.cellNe[cellId.toNat]!)
        (Algorithm.getRemapCell dst src.cellSw[cellId.toNat]!)
        (Algorithm.getRemapCell dst src.cellSe[cellId.toNat]!)).2.overflow = 0
  · have ⟨hn31, hnsr⟩ := internCellNode_res_bounds
      (lvl := src.cellLevel[cellId.toNat]!)
      (nw := Algorithm.getRemapCell dst src.cellNw[cellId.toNat]!)
      (ne := Algorithm.getRemapCell dst src.cellNe[cellId.toNat]!)
      (sw := Algorithm.getRemapCell dst src.cellSw[cellId.toNat]!)
      (se := Algorithm.getRemapCell dst src.cellSe[cellId.toNat]!) hdC hov1
    rw [internCellNode_size_cellStepRes] at hnsr
    clear hd4 hdC hs4 hl4_rm
    cases copyMemos <;> (
      simp only [Bool.false_eq_true, ite_false, ite_true]
      apply runJvmRes_map_of_runJvmResFast0 _ 350 _ _ _ rfl
      flat_step_blk_opaque f_Algorithm_copyCellTryStep_prog
      (conv => lhs; rw [ite_eq_left (by dsimp only [getArenaU8]; rw [u8_sext_beq_five, h5b]; decide)])
      flat_norm_opaque
      step_flat_tree f_Algorithm_copyCellTryStep_prog
      all_goals (simp only [Algorithm.copyCellTryStep, h5b, Bool.false_eq_true, ↓reduceIte]; close_flat_leaf))
  · have hov1_bne : ((dst.internCellNode src.cellLevel[cellId.toNat]!
        (Algorithm.getRemapCell dst src.cellNw[cellId.toNat]!)
        (Algorithm.getRemapCell dst src.cellNe[cellId.toNat]!)
        (Algorithm.getRemapCell dst src.cellSw[cellId.toNat]!)
        (Algorithm.getRemapCell dst src.cellSe[cellId.toNat]!)).2.overflow != 0) = true := bne_iff_ne.mpr hov1
    clear hd4 hdC hs4 hl4_rm
    cases copyMemos
    · simp only [Bool.false_eq_true, ite_false]
      apply runJvmRes_map_of_runJvmResFast0 _ 350 _ _ _ rfl
      flat_step_blk_opaque f_Algorithm_copyCellTryStep_prog
      (conv => lhs; rw [ite_eq_left (by dsimp only [getArenaU8]; rw [u8_sext_beq_five, h5b]; decide)])
      flat_norm_opaque
      step_flat_tree_with f_Algorithm_copyCellTryStep_prog using hov1
      all_goals (simp only [Algorithm.copyCellTryStep, h5b, Bool.false_eq_true, hov1_bne, ↓reduceIte]; close_flat_leaf)
    · simp only [ite_true]
      apply runJvmRes_map_of_runJvmResFast0 _ 350 _ _ _ rfl
      flat_step_blk_opaque f_Algorithm_copyCellTryStep_prog
      (conv => lhs; rw [ite_eq_left (by dsimp only [getArenaU8]; rw [u8_sext_beq_five, h5b]; decide)])
      flat_norm_opaque
      step_flat_tree_with f_Algorithm_copyCellTryStep_prog using hov1
      all_goals (simp only [Algorithm.copyCellTryStep, h5b, Bool.false_eq_true, hov1_bne, ↓reduceIte]; close_flat_leaf)

theorem copyCellTryStep_equiv (dst src : Algorithm.FlatHashLifeArena) (cellId : UInt32) (copyMemos : Bool)
    (hok : arenaCopyCellTryStepOk dst src cellId = true) :
    (runJvmRes 350 f_Algorithm_copyCellTryStep_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, (.ext (.arenaRef 1))), (2, .i32 cellId),
        (3, .i32 (if copyMemos then 1 else 0))] [dst, src])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (Algorithm.copyCellTryStep dst src cellId copyMemos).1,
        [(Algorithm.copyCellTryStep dst src cellId copyMemos).2, src]) := by
  by_cases h5 : src.cellLevel[cellId.toNat]! = 5
  · exact copyCellTryStep_lvl5_equiv dst src cellId copyMemos hok h5
  · exact copyCellTryStep_lvlGt5_equiv dst src cellId copyMemos hok h5

set_option maxHeartbeats 800000 in
theorem computePopulation_equiv (arena : Algorithm.FlatHashLifeArena) (lvl : UInt8) (nw ne sw se : UInt32)
    (hnw4 : L4IdxBounds arena nw) (hne4 : L4IdxBounds arena ne)
    (hsw4 : L4IdxBounds arena sw) (hse4 : L4IdxBounds arena se)
    (hnwC : CellIdxBounds arena nw) (hneC : CellIdxBounds arena ne)
    (hswC : CellIdxBounds arena sw) (hseC : CellIdxBounds arena se) :
    runJvm 1500 f_Algorithm_computePopulation_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 lvl.toUInt32),
        (2, .i32 nw), (3, .i32 ne), (4, .i32 sw), (5, .i32 se)] [arena]) =
      some (.i64 (Algorithm.computePopulation arena lvl nw ne sw se)) := by
  rcases hnw4 with ⟨_, _, _, _, _, _, _⟩; rcases hne4 with ⟨_, _, _, _, _, _, _⟩
  rcases hsw4 with ⟨_, _, _, _, _, _, _⟩; rcases hse4 with ⟨_, _, _, _, _, _, _⟩
  rcases hnwC with ⟨_, _, _, _, _, _, _, _⟩; rcases hneC with ⟨_, _, _, _, _, _, _, _⟩
  rcases hswC with ⟨_, _, _, _, _, _, _, _⟩; rcases hseC with ⟨_, _, _, _, _, _, _, _⟩
  apply runJvm_of_runJvmValFast0 1500 _ _ _ rfl
  step_flat_tree f_Algorithm_computePopulation_prog
  all_goals (
    try simp only [getArenaU64, decide_eq_true_eq, u8_toUInt32_beq_five, beq_iff_eq] at *
    try simp only [Algorithm.computePopulation, Algorithm.popLevel4Id, Algorithm.popCellId,
      Algorithm.popcount64, shift_and_63_1, shift_and_63_2, shift_and_63_4, shift_and_63_56,
      beq_self_eq_true, beq_iff_eq, ite_true, ite_false, ui64_add_zero, ui64_zero_add, UInt64.add_assoc, *])

end Algorithm.JvmVerification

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

namespace Algorithm.JvmVerification
open Algorithm.JvmBytecode

def sb23OpaqueConsts : Array Lean.Name := #[
  ``Algorithm.FlatHashLifeArena.internCellNode,
  ``Algorithm.FlatHashLifeArena.internLevel4,
  ``Algorithm.FlatHashLifeArena.expandFrame,
  ``Algorithm.FlatHashLifeArena.expandLevel4Centered,
  ``Algorithm.FlatHashLifeArena.centeredSubnode,
  ``Algorithm.FlatHashLifeArena.centeredHorizontal,
  ``Algorithm.FlatHashLifeArena.centeredVertical,
  ``Algorithm.FlatHashLifeArena.centeredSubSubnode,
  ``Algorithm.FlatHashLifeArena.quadrantNW,
  ``Algorithm.FlatHashLifeArena.quadrantNE,
  ``Algorithm.FlatHashLifeArena.quadrantSW,
  ``Algorithm.FlatHashLifeArena.quadrantSE,
  ``Algorithm.FlatHashLifeArena.stepLevel4,
  ``Algorithm.FlatHashLifeArena.copyL4From,
  ``Algorithm.FlatHashLifeArena.initRemapL4Loop,
  ``Algorithm.FlatHashLifeArena.initRemapCellLoop,
  ``Algorithm.FlatHashLifeArena.initEmptyNodesLoop,
  ``Algorithm.FlatHashLifeArena.copyCellFromLoop,
  ``Algorithm.FlatHashLifeArena.stepCellSerialLoop,
  ``Algorithm.FlatHashLifeArena.canCopySubgraphFrom,
  ``Algorithm.FlatHashLifeArena.setOverflow,
  ``Algorithm.FlatHashLifeArena.setRemapL4,
  ``Algorithm.FlatHashLifeArena.setRemapCell,
  ``Algorithm.FlatHashLifeArena.setCellStepRes,
  ``Algorithm.FlatHashLifeArena.setL4StepRes,
  ``Algorithm.getRemapCell,
  ``Algorithm.getCellStepRes,
  ``Algorithm.computeLevel4NextGen16x16UInt,
  ``Algorithm.centeredSubSubnodeSizeCell,
  ``Algorithm.emptyNodeForLevel,
  ``Algorithm.computePopulation,
  ``Algorithm.popLevel4Id,
  ``Algorithm.popCellId,
  ``Algorithm.centeredSubnodeLevel4, ``Algorithm.popcount64,
  ``Algorithm.copyCellTryStep,
  ``arenaValidGraph, ``arenaL4TableOk, ``arenaCellTableOk,
  ``arenaL4IdxOk, ``arenaCellIdxOk, ``arenaCellChildrenOk,
  ``arenaSubSubSizeOk, ``arenaCenteredSubnodeOk, ``arenaCenteredHorizOk,
  ``arenaCenteredVertOk, ``arenaCenteredSubSubnodeOk, ``arenaFrameBaseOk,
  ``arenaExpandFrameOk, ``arenaExpandFrameIfNeededOk, ``arenaCopyL4Ok,
  ``arenaCopyCellTryStepOk, ``arenaCopyCellLoopOk, ``arenaStepSerialLoopOk
]

def sb23UnwrapLhs (lhs : Lean.Expr) : Lean.Expr :=
  let lhs := lhs.consumeMData
  if lhs.isAppOfArity ``Option.map 4 then (lhs.getArg! 3).consumeMData else lhs

def sb23ExtractStrLit? (e : Lean.Expr) : Lean.MetaM (Option String) := do
  let e ← Lean.Meta.whnf e
  match e with
  | .lit (.strVal s) => return some s
  | _ => return none

elab "flat_step_through" methodName:str : tactic =>
  Lean.Meta.withCanUnfoldPred
    (fun cfg cinfo =>
      if sb23OpaqueConsts.contains cinfo.name then return false
      else Lean.Meta.canUnfoldDefault cfg cinfo) do
    for _ in [:400] do
      if (← Lean.Elab.Tactic.getUnsolvedGoals).isEmpty then break
      let tgt := (← Lean.Elab.Tactic.getMainTarget).consumeMData
      let some (_, lhs, _) := tgt.eq? | break
      let inner := sb23UnwrapLhs lhs
      let isTarget ←
        if inner.isAppOfArity ``runJvmResFast 5 || inner.isAppOfArity ``runJvmValFast 5 then
          let instrs ← Lean.Meta.whnf (inner.getArg! 3)
          if instrs.isAppOfArity ``List.cons 3 then
            let instr ← Lean.Meta.whnf (instrs.getArg! 1)
            let args := instr.getAppArgs
            if args.size >= 2 then
              match ← sb23ExtractStrLit? args[1]! with
              | some m => pure (m == methodName.getString)
              | none => pure false
            else pure false
          else pure false
        else pure false
      if ← tryStepFlatInvoke then
        if isTarget then break
        continue
      else if ← isRunJvmAtFlatNonStop then
        Lean.Elab.Tactic.evalTactic (← `(tactic| flat_step_one_chunk))
      else break

elab "flat_step_opaque" : tactic =>
  Lean.Meta.withCanUnfoldPred
    (fun cfg cinfo =>
      if sb23OpaqueConsts.contains cinfo.name then return false
      else Lean.Meta.canUnfoldDefault cfg cinfo) do
    Lean.Elab.Tactic.evalTactic (← `(tactic| flat_step_nonbranch_chunks))

elab "flat_step_blk_opaque" prog:ident : tactic =>
  Lean.Meta.withCanUnfoldPred
    (fun cfg cinfo =>
      if sb23OpaqueConsts.contains cinfo.name then return false
      else Lean.Meta.canUnfoldDefault cfg cinfo) do
    Lean.Elab.Tactic.evalTactic (← `(tactic| flat_step_blk $prog))

elab "flat_norm_opaque" : tactic =>
  Lean.Meta.withCanUnfoldPred
    (fun cfg cinfo =>
      if sb23OpaqueConsts.contains cinfo.name then return false
      else Lean.Meta.canUnfoldDefault cfg cinfo) do
    Lean.Elab.Tactic.evalTactic (← `(tactic| (conv => lhs; arg 2; norm_jvm_locals; norm_flat_run; jvm_whnf_run_args)))

/-- Bounds certifying that `id` is a valid non-negative index into all L4 arena arrays. -/
def L4IdxBounds (arena : Algorithm.FlatHashLifeArena) (id : UInt32) : Prop :=
  id.toNat < 2147483648 ∧
  id.toNat < arena.l4Nw.size ∧ id.toNat < arena.l4Ne.size ∧
  id.toNat < arena.l4Sw.size ∧ id.toNat < arena.l4Se.size ∧
  id.toNat < arena.l4StepRes.size ∧ id.toNat < arena.l4HasRes.size

/-- Bounds certifying that `id` is a valid non-negative index into all Cell arena arrays. -/
def CellIdxBounds (arena : Algorithm.FlatHashLifeArena) (id : UInt32) : Prop :=
  id.toNat < 2147483648 ∧
  id.toNat < arena.cellNw.size ∧ id.toNat < arena.cellNe.size ∧
  id.toNat < arena.cellSw.size ∧ id.toNat < arena.cellSe.size ∧
  id.toNat < arena.cellLevel.size ∧ id.toNat < arena.cellPop.size ∧
  id.toNat < arena.cellStepRes.size

/-- Bounds certifying that an arena's L4 and Cell children of `id` are in-bounds (for 1-level traversals). -/
def CellChildrenBounds (arena : Algorithm.FlatHashLifeArena) (id : UInt32) : Prop :=
  CellIdxBounds arena id ∧
  L4IdxBounds arena arena.cellNw[id.toNat]! ∧ L4IdxBounds arena arena.cellNe[id.toNat]! ∧
  L4IdxBounds arena arena.cellSw[id.toNat]! ∧ L4IdxBounds arena arena.cellSe[id.toNat]! ∧
  CellIdxBounds arena arena.cellNw[id.toNat]! ∧ CellIdxBounds arena arena.cellNe[id.toNat]! ∧
  CellIdxBounds arena arena.cellSw[id.toNat]! ∧ CellIdxBounds arena arena.cellSe[id.toNat]!

/-- Bounds certifying 2-level child/grandchild/great-grandchild validity for `centeredSubSubnode` and `centeredSubSubnodeSizeCell`. -/
def CellGrandchildrenBounds (arena : Algorithm.FlatHashLifeArena) (id : UInt32) : Prop :=
  CellChildrenBounds arena id ∧
  let nw := arena.cellNw[id.toNat]!
  let ne := arena.cellNe[id.toNat]!
  let sw := arena.cellSw[id.toNat]!
  let se := arena.cellSe[id.toNat]!
  let nw_se := arena.cellSe[nw.toNat]!
  let ne_sw := arena.cellSw[ne.toNat]!
  let sw_ne := arena.cellNe[sw.toNat]!
  let se_nw := arena.cellNw[se.toNat]!
  L4IdxBounds arena nw_se ∧ L4IdxBounds arena ne_sw ∧ L4IdxBounds arena sw_ne ∧ L4IdxBounds arena se_nw ∧
  CellIdxBounds arena nw_se ∧ CellIdxBounds arena ne_sw ∧ CellIdxBounds arena sw_ne ∧ CellIdxBounds arena se_nw ∧
  L4IdxBounds arena arena.cellSe[nw_se.toNat]! ∧ L4IdxBounds arena arena.cellSw[ne_sw.toNat]! ∧
  L4IdxBounds arena arena.cellNe[sw_ne.toNat]! ∧ L4IdxBounds arena arena.cellNw[se_nw.toNat]! ∧
  CellIdxBounds arena arena.cellSe[nw_se.toNat]! ∧ CellIdxBounds arena arena.cellSw[ne_sw.toNat]! ∧
  CellIdxBounds arena arena.cellNe[sw_ne.toNat]! ∧ CellIdxBounds arena arena.cellNw[se_nw.toNat]!

theorem getRemapCell_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId : UInt32)
    (h31 : nodeId.toNat < 2147483648) (hsz : nodeId.toNat < arena.remapCell.size) :
    runJvm 30 f_Algorithm_getRemapCell_prog (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId)] [arena]) =
      some (.i32 (Algorithm.getRemapCell arena nodeId)) := by
  apply runJvm_of_runJvmValFast0 30 _ _ _ rfl
  step_flat_tree f_Algorithm_getRemapCell_prog
  all_goals (simp only [Algorithm.getRemapCell]; close_flat_leaf)

theorem getCellStepRes_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId : UInt32)
    (h31 : nodeId.toNat < 2147483648) (hsz : nodeId.toNat < arena.cellStepRes.size) :
    runJvm 30 f_Algorithm_getCellStepRes_prog (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId)] [arena]) =
      some (.i32 (Algorithm.getCellStepRes arena nodeId)) := by
  apply runJvm_of_runJvmValFast0 30 _ _ _ rfl
  step_flat_tree f_Algorithm_getCellStepRes_prog
  all_goals (simp only [Algorithm.getCellStepRes]; close_flat_leaf)

private theorem internLevel4_res_bounds {a : Algorithm.FlatHashLifeArena} {nw ne sw se : UInt64}
    (h4 : arenaL4TableOk a = true) (hov : (a.internLevel4 nw ne sw se).2.overflow = 0) :
    (a.internLevel4 nw ne sw se).1.toNat < 2147483648 ∧
    (a.internLevel4 nw ne sw se).1.toNat < (a.internLevel4 nw ne sw se).2.l4StepRes.size ∧
    (a.internLevel4 nw ne sw se).1.toNat < (a.internLevel4 nw ne sw se).2.l4HasRes.size := by
  have h4' := arenaL4TableOk_internLevel4 (nw := nw) (ne := ne) (sw := sw) (se := se) h4
  have hr_lt : (a.internLevel4 nw ne sw se).1 < (a.internLevel4 nw ne sw se).2.l4Count := by
    unfold Algorithm.FlatHashLifeArena.internLevel4 at hov ⊢
    dsimp +zetaHave only at hov ⊢
    by_cases hov0 : (a.overflow != 0) = true
    · simp only [hov0, ↓reduceIte] at hov ⊢
      exact absurd hov (bne_iff_ne.mp hov0)
    · simp only [hov0, Bool.false_eq_true, ↓reduceIte] at hov ⊢
      by_cases hz : (nw == 0 && ne == 0 && sw == 0 && se == 0 && decide (a.l4Count > 0)) = true
      · simp only [hz, ↓reduceIte] at hov ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
        exact hz.2
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hov ⊢
        by_cases hfound : (Algorithm.probeLevel4 a
            a.l4Buckets[(Algorithm.level4Hash nw ne sw se &&& a.l4Mask).toNat]! nw ne sw se (a.l4Count + 1) !=
            Algorithm.EMPTY_BUCKET) = true
        · simp only [hfound, ↓reduceIte] at hov ⊢
          rcases probeLevel4_lt_l4Count a
            a.l4Buckets[(Algorithm.level4Hash nw ne sw se &&& a.l4Mask).toNat]! nw ne sw se (a.l4Count + 1) with he | hlt
          · exact absurd he (bne_iff_ne.mp hfound)
          · exact hlt
        · simp only [hfound, Bool.false_eq_true, ↓reduceIte] at hov ⊢
          by_cases hcap : a.l4Count ≥ a.l4Mask + 1
          · simp only [hcap, ↓reduceIte] at hov
            exact absurd hov (by decide)
          · simp only [hcap, ↓reduceIte]
            have h4_unp := h4
            unfold arenaL4TableOk at h4_unp
            simp only [Bool.and_eq_true] at h4_unp
            have hcap31 : a.l4Mask.toNat + 1 < 2147483648 := of_decide_eq_true h4_unp.1.1.1.1.1.1.1.1.1
            have hlt_cap : a.l4Count.toNat < (a.l4Mask + 1).toNat := by
              have : ¬((a.l4Mask + 1).toNat ≤ a.l4Count.toNat) := hcap; omega
            have hm1 : (a.l4Mask + 1).toNat = a.l4Mask.toNat + 1 := by
              rw [UInt32.toNat_add]; simp only [UInt32.toNat_one]; omega
            have hinc : (a.l4Count + 1).toNat = a.l4Count.toNat + 1 := by
              rw [UInt32.toNat_add]; simp only [UInt32.toNat_one]; omega
            exact UInt32.lt_iff_toNat_lt.mpr (by omega)
  have hidx := arenaL4IdxOk_of_table h4' hr_lt
  simp only [arenaL4IdxOk, Bool.and_eq_true, decide_eq_true_eq] at hidx
  exact ⟨hidx.1.1.1.1.1.1, hidx.1.2, hidx.2⟩

theorem internCellNode_res_bounds {a : Algorithm.FlatHashLifeArena} {lvl : UInt8}
    {nw ne sw se : UInt32} (hC : arenaCellTableOk a = true)
    (hov : (a.internCellNode lvl nw ne sw se).2.overflow = 0) :
    (a.internCellNode lvl nw ne sw se).1.toNat < 2147483648 ∧
    (a.internCellNode lvl nw ne sw se).1.toNat < (a.internCellNode lvl nw ne sw se).2.cellStepRes.size := by
  have hC' := arenaCellTableOk_internCellNode (lvl := lvl) (nw := nw) (ne := ne) (sw := sw) (se := se) hC
  have hr_lt : (a.internCellNode lvl nw ne sw se).1 < (a.internCellNode lvl nw ne sw se).2.cellCount := by
    unfold Algorithm.FlatHashLifeArena.internCellNode at hov ⊢
    dsimp +zetaHave only at hov ⊢
    by_cases hov0 : (a.overflow != 0) = true
    · simp only [hov0, ↓reduceIte] at hov ⊢
      exact absurd hov (bne_iff_ne.mp hov0)
    · simp only [hov0, Bool.false_eq_true, ↓reduceIte] at hov ⊢
      by_cases hemp : (decide (lvl ≥ 5) && decide (lvl ≤ 60) && decide (a.cellCount ≥ 56) &&
          nw == Algorithm.emptyNodeForLevel (lvl.toUInt32 - 1) &&
          ne == Algorithm.emptyNodeForLevel (lvl.toUInt32 - 1) &&
          sw == Algorithm.emptyNodeForLevel (lvl.toUInt32 - 1) &&
          se == Algorithm.emptyNodeForLevel (lvl.toUInt32 - 1)) = true
      · simp only [hemp, ↓reduceIte] at hov ⊢
        simp only [Bool.and_eq_true] at hemp
        have hlo : 5 ≤ lvl.toNat := of_decide_eq_true hemp.1.1.1.1.1.1
        have hhi : lvl.toNat ≤ 60 := of_decide_eq_true hemp.1.1.1.1.1.2
        have h56 : 56 ≤ a.cellCount.toNat := of_decide_eq_true hemp.1.1.1.1.2
        have hge5u : (5 : UInt32) ≤ lvl.toUInt32 := UInt32.le_iff_toNat_le.mpr (by
          rw [UInt8.toNat_toUInt32]; change 5 ≤ lvl.toNat; omega)
        unfold Algorithm.emptyNodeForLevel
        split
        · rename_i hlt
          have : lvl.toUInt32.toNat ≤ (4 : UInt32).toNat := UInt32.le_iff_toNat_le.mp hlt
          rw [UInt8.toNat_toUInt32] at this; change lvl.toNat ≤ 4 at this; omega
        · apply UInt32.lt_iff_toNat_lt.mpr
          rw [UInt32.toNat_sub_of_le lvl.toUInt32 5 hge5u, UInt8.toNat_toUInt32]
          change lvl.toNat - 5 < a.cellCount.toNat; omega
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hov ⊢
        by_cases hfound : (Algorithm.probeCellNode a
            a.cellBuckets[(Algorithm.cellNodeHash lvl.toUInt32 nw ne sw se &&& a.cellMask).toNat]! lvl nw ne sw se (a.cellCount + 1) !=
            Algorithm.EMPTY_BUCKET) = true
        · simp only [hfound, ↓reduceIte] at hov ⊢
          rcases probeCellNode_lt_cellCount_and_lvl a
            a.cellBuckets[(Algorithm.cellNodeHash lvl.toUInt32 nw ne sw se &&& a.cellMask).toNat]! lvl nw ne sw se (a.cellCount + 1) with he | hlt
          · exact absurd he (bne_iff_ne.mp hfound)
          · exact hlt.1
        · simp only [hfound, Bool.false_eq_true, ↓reduceIte] at hov ⊢
          by_cases hcap : a.cellCount ≥ a.cellMask + 1
          · simp only [hcap, ↓reduceIte] at hov
            exact absurd hov (by decide)
          · simp only [hcap, ↓reduceIte]
            have hC_unp := hC
            unfold arenaCellTableOk at hC_unp
            simp only [Bool.and_eq_true] at hC_unp
            have hcap31 : a.cellMask.toNat + 1 < 2147483648 := of_decide_eq_true hC_unp.1.1.1.1.1.1.1.1.1.1
            have hlt_cap : a.cellCount.toNat < (a.cellMask + 1).toNat := by
              have : ¬((a.cellMask + 1).toNat ≤ a.cellCount.toNat) := hcap; omega
            have hm1 : (a.cellMask + 1).toNat = a.cellMask.toNat + 1 := by
              rw [UInt32.toNat_add]; simp only [UInt32.toNat_one]; omega
            have hinc : (a.cellCount + 1).toNat = a.cellCount.toNat + 1 := by
              rw [UInt32.toNat_add]; simp only [UInt32.toNat_one]; omega
            exact UInt32.lt_iff_toNat_lt.mpr (by omega)
  have hidx := arenaCellIdxOk_of_table hC' hr_lt
  simp only [arenaCellIdxOk, Bool.and_eq_true, decide_eq_true_eq] at hidx
  exact ⟨hidx.1.1.1.1.1.1.1, hidx.2⟩

private theorem stepLevel4_preserves_l4Table {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (h : arenaL4TableOk a = true) :
    arenaL4TableOk (a.stepLevel4 id).2 = true ∧
    (a.stepLevel4 id).2.cellStepRes.size = a.cellStepRes.size := by
  unfold Algorithm.FlatHashLifeArena.stepLevel4
  dsimp +zetaHave only
  split
  · exact ⟨h, rfl⟩
  · split
    · exact ⟨h, rfl⟩
    · refine ⟨?_, rfl⟩
      unfold arenaL4TableOk at h ⊢
      unfold Algorithm.FlatHashLifeArena.setL4StepRes
      simpa [Array.size_set!] using h

private theorem stepLevel4_guard_of_table {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (h : arenaL4TableOk a = true) :
    (!(id < a.l4Count) || arenaL4IdxOk a id) = true := by
  by_cases hlt : id < a.l4Count
  · simp [hlt, arenaL4IdxOk_of_table h hlt]
  · simp [hlt]

theorem flatHashLifeArena_expandFrameIfNeeded_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId base : UInt32)
    (hok : arenaExpandFrameIfNeededOk arena nodeId base = true) :
    (runJvmRes 30 f_Algorithm_FlatHashLifeArena_expandFrameIfNeeded_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId), (2, .i32 base)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.unit, [arena.expandFrameIfNeeded nodeId base]) := by
  unfold arenaExpandFrameIfNeededOk at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨h31, hsz⟩, hrest⟩
  by_cases hdone : arena.remapL4[(base + 1).toNat]! = Algorithm.UNCOMPUTED
  · have hexp : arenaExpandFrameOk arena nodeId base = true := by
      rcases hrest with hne | hexp
      · exact absurd hdone hne
      · exact hexp
    apply runJvmRes_map_of_runJvmResFast0 _ 30 _ _ _ rfl
    step_flat_tree f_Algorithm_FlatHashLifeArena_expandFrameIfNeeded_prog
    all_goals (simp only [Algorithm.FlatHashLifeArena.expandFrameIfNeeded]; close_flat_leaf)
  · apply runJvmRes_map_of_runJvmResFast0 _ 30 _ _ _ rfl
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_expandFrameIfNeeded_prog
    (conv => lhs; rw [ite_eq_right (by dsimp only [getArenaU32]; simpa [Algorithm.UNCOMPUTED] using hdone)])
    flat_norm_opaque
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_expandFrameIfNeeded_prog
    simp only [Algorithm.FlatHashLifeArena.expandFrameIfNeeded,
      show (arena.remapL4[(base + 1).toNat]! == Algorithm.UNCOMPUTED) = false from beq_false_of_ne hdone,
      Bool.false_eq_true, ↓reduceIte]

theorem flatHashLifeArena_needToExpandCell_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId : UInt32)
    (h31 : nodeId.toNat < 2147483648) (hsz : nodeId.toNat < arena.cellPop.size)
    (hok : arenaSubSubSizeOk arena nodeId = true) :
    runJvm 40 f_Algorithm_FlatHashLifeArena_needToExpandCell_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId)] [arena]) =
      some (.i32 (if arena.needToExpandCell nodeId then 1 else 0)) := by
  apply runJvm_of_runJvmValFast0 40 _ _ _ rfl
  step_flat_tree f_Algorithm_FlatHashLifeArena_needToExpandCell_prog
  all_goals (simp only [Algorithm.FlatHashLifeArena.needToExpandCell]; close_flat_leaf)

theorem flatHashLifeArena_combineQuadrants_equiv (arena : Algorithm.FlatHashLifeArena)
    (nodeId : UInt32) (lvl : UInt8) (r_nw r_ne r_sw r_se : UInt32)
    (h4 : arenaL4TableOk arena = true) (hC : arenaCellTableOk arena = true)
    (h31 : nodeId.toNat < 2147483648) (hsz : nodeId.toNat < arena.cellStepRes.size) :
    (runJvmRes 60 f_Algorithm_FlatHashLifeArena_combineQuadrants_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId), (2, .i32 lvl.toUInt32),
        (3, .i32 r_nw), (4, .i32 r_ne), (5, .i32 r_sw), (6, .i32 r_se)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (arena.combineQuadrants nodeId lvl r_nw r_ne r_sw r_se).1,
        [(arena.combineQuadrants nodeId lvl r_nw r_ne r_sw r_se).2]) := by
  apply runJvmRes_map_of_runJvmResFast0 _ 60 _ _ _ rfl
  step_flat_tree f_Algorithm_FlatHashLifeArena_combineQuadrants_prog
  all_goals
    try rw [u8_sub1_u32_jvm]
    simp only [Algorithm.FlatHashLifeArena.combineQuadrants]
    close_flat_leaf

theorem copySubgraphInto_equiv (dst src : Algorithm.FlatHashLifeArena) (rootId : UInt32) (copyMemos : Bool)
    (hd4 : arenaL4TableOk dst = true) (hdC : arenaCellTableOk dst = true)
    (hs4 : arenaL4TableOk src = true) (hsC : arenaCellTableOk src = true)
    (hrm4 : dst.remapL4.size < 2147483648) (hrmC : dst.remapCell.size < 2147483648) :
    (runJvmRes 80 f_Algorithm_copySubgraphInto_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, (.ext (.arenaRef 1))), (2, .i32 rootId),
        (3, .i32 (if copyMemos then 1 else 0))] [dst, src])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.unit, [Algorithm.copySubgraphInto dst src rootId copyMemos, src]) := by
  by_cases hcan : dst.canCopySubgraphFrom src = true
  · have hcan' := hcan
    simp only [Algorithm.FlatHashLifeArena.canCopySubgraphFrom, Algorithm.copyStackDepth,
      Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at hcan'
    rcases hcan' with ⟨⟨hl4_le, h256_le⟩, hcc_le⟩
    have hrm4_toNat : dst.remapL4.size.toUInt32.toNat = dst.remapL4.size := by
      simp only [Nat.toUInt32]; exact Nat.mod_eq_of_lt (by omega)
    have hrmC_toNat : dst.remapCell.size.toUInt32.toNat = dst.remapCell.size := by
      simp only [Nat.toUInt32]; exact Nat.mod_eq_of_lt (by omega)
    have hsub256 : (dst.remapCell.size.toUInt32 - 256).toNat = dst.remapCell.size - 256 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr h256_le), hrmC_toNat]; rfl
    rw [hrm4_toNat] at hl4_le
    rw [hrmC_toNat] at h256_le
    change 256 ≤ dst.remapCell.size at h256_le
    rw [hsub256] at hcc_le
    have hcc_add : src.cellCount.toNat + 256 ≤ dst.remapCell.size := by omega
    have h1sz := initRemapL4Loop_remap_size dst 0 src.l4Count
    have h2sz := initRemapCellLoop_remap_size (dst.initRemapL4Loop 0 src.l4Count) 0 src.cellCount
    have hcopy_ok : arenaCopyCellLoopOk
        (((dst.initRemapL4Loop 0 src.l4Count).initRemapCellLoop 0 src.cellCount).setRemapCell src.cellCount rootId)
        src src.cellCount 1 = true := by
      unfold arenaCopyCellLoopOk Algorithm.FlatHashLifeArena.setRemapCell
      dsimp only
      simp only [Array.size_set!, Bool.and_eq_true, decide_eq_true_eq, h2sz.1, h1sz.1, h2sz.2, h1sz.2]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hs4⟩, hsC⟩, hl4_le⟩, by omega⟩, hrmC⟩, hcc_add⟩, by decide⟩
      · exact arenaL4TableOk_initRemapCellLoop (arenaL4TableOk_initRemapL4Loop hd4)
      · exact arenaCellTableOk_initRemapCellLoop (arenaCellTableOk_initRemapL4Loop hdC)
    have h1_rmC : (dst.initRemapL4Loop 0 src.l4Count).remapCell.size = dst.remapCell.size := h1sz.2
    have h2_rmC : ((dst.initRemapL4Loop 0 src.l4Count).initRemapCellLoop 0 src.cellCount).remapCell.size = dst.remapCell.size := by
      rw [h2sz.2, h1sz.2]
    have h0_31 : (0 : UInt32).toNat < 2147483648 := by decide
    have h0_eq : (0 : UInt32).toNat = 0 := rfl
    have hinit4_guard : (!(0 < src.l4Count) || (src.l4Count.toNat < 2147483648 && src.l4Count.toNat ≤ dst.remapL4.size)) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact Or.inr ⟨by omega, hl4_le⟩
    have hinitC_guard : (!(0 < src.cellCount) ||
        (src.cellCount.toNat < 2147483648 && src.cellCount.toNat ≤ (dst.initRemapL4Loop 0 src.l4Count).remapCell.size)) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact Or.inr ⟨by omega, by omega⟩
    apply runJvmRes_map_of_runJvmResFast0 _ 80 _ _ _ rfl
    flat_step_blk_opaque f_Algorithm_copySubgraphInto_prog
    (conv => lhs; rw [ite_eq_left (by simp [hcan])])
    flat_norm_opaque
    flat_step_blk_opaque f_Algorithm_copySubgraphInto_prog
    by_cases hge : src.cellCount ≤ rootId
    · (conv => lhs; rw [ite_eq_left (by rw [compareUnsigned_sle']; exact decide_eq_true hge)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_copySubgraphInto_prog
      simp only [Algorithm.copySubgraphInto, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ge_iff_le, hge]
    · (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge]; exact Bool.false_ne_true)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_copySubgraphInto_prog
      have hcm : ((if copyMemos then (1 : UInt32) else 0) != 0) = copyMemos := by cases copyMemos <;> rfl
      simp only [Algorithm.copySubgraphInto, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ge_iff_le, hge, hcm]
  · have hcan_f : dst.canCopySubgraphFrom src = false := Bool.eq_false_iff.mpr hcan
    apply runJvmRes_map_of_runJvmResFast0 _ 80 _ _ _ rfl
    flat_step_blk_opaque f_Algorithm_copySubgraphInto_prog
    (conv => lhs; rw [ite_eq_right (by simp [hcan_f])])
    flat_norm_opaque
    flat_step_blk_opaque f_Algorithm_copySubgraphInto_prog
    simp only [Algorithm.copySubgraphInto, hcan_f, Bool.not_false, ↓reduceIte]

theorem flatHashLifeArena_stepLevel4_equiv (arena : Algorithm.FlatHashLifeArena) (l4Id : UInt32)
    (hb : L4IdxBounds arena l4Id) :
    (runJvmRes 80 f_Algorithm_FlatHashLifeArena_stepLevel4_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 l4Id)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i64 (arena.stepLevel4 l4Id).1, [(arena.stepLevel4 l4Id).2]) := by
  rcases hb with ⟨_, _, _, _, _, _, _⟩
  apply runJvmRes_map_of_runJvmResFast0 _ 80 _ _ _ rfl
  step_flat_tree f_Algorithm_FlatHashLifeArena_stepLevel4_prog
  all_goals (simp only [Algorithm.FlatHashLifeArena.stepLevel4]; close_flat_leaf)

theorem flatHashLifeArena_stepCellSerial_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId : UInt32)
    (hv : arenaValidGraph arena = true) (hrm31 : arena.remapL4.size < 2147483648) :
    (runJvmRes 80 f_Algorithm_FlatHashLifeArena_stepCellSerial_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (arena.stepCellSerial nodeId).1, [(arena.stepCellSerial nodeId).2]) := by
  have hct := arenaValidGraph_cellTable hv
  have hget_ok : (!(nodeId < arena.cellCount) || (nodeId.toNat < 2147483648 && nodeId.toNat < arena.cellStepRes.size)) = true := by
    by_cases hlt : nodeId < arena.cellCount
    · have hidx := arenaCellIdxOk_of_table hct hlt
      simp only [arenaCellIdxOk, Bool.and_eq_true, decide_eq_true_eq] at hidx
      simp [hlt, hidx.1.1.1.1.1.1.1, hidx.2]
    · simp [hlt]
  have hrm_u32 : arena.remapL4.size.toUInt32.toNat = arena.remapL4.size := by
    simp only [Nat.toUInt32]; exact Nat.mod_eq_of_lt (by omega)
  have hdiv_toNat : (arena.remapL4.size.toUInt32 / 5).toNat = arena.remapL4.size / 5 := by
    rw [UInt32.toNat_div, hrm_u32]; rfl
  by_cases hlim : arena.remapL4.size.toUInt32 / 5 = 0
  · apply runJvmRes_map_of_runJvmResFast0 _ 80 _ _ _ rfl
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_stepCellSerial_prog
    (conv => lhs; rw [ite_eq_left (by simp [getArenaU32, hlim])])
    flat_norm_opaque
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_stepCellSerial_prog
    simp only [Algorithm.FlatHashLifeArena.stepCellSerial, Algorithm.stepFrameWidth,
      hlim, beq_self_eq_true, ↓reduceIte, Algorithm.UNCOMPUTED]
  · have hdiv_pos : 0 < (arena.remapL4.size.toUInt32 / 5).toNat := by
      apply Nat.pos_of_ne_zero; intro hz
      exact hlim (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
    have hrm_ge5 : 5 ≤ arena.remapL4.size := by omega
    have h0_31 : (0 : UInt32).toNat < 2147483648 := by decide
    have h1_31 : (1 : UInt32).toNat < 2147483648 := by decide
    have h0_sz : (0 : UInt32).toNat < arena.remapL4.size := by change 0 < _; omega
    have h1_sz0 : (1 : UInt32).toNat < arena.remapL4.size := by change 1 < _; omega
    have h1_sz : (1 : UInt32).toNat < (arena.setRemapL4 0 nodeId).remapL4.size := by
      simp [Algorithm.FlatHashLifeArena.setRemapL4]; omega
    have hloop_ok : arenaStepSerialLoopOk
        ((arena.setRemapL4 0 nodeId).setRemapL4 1 Algorithm.UNCOMPUTED)
        1 (arena.remapL4.size.toUInt32 / 5) = true :=
      arenaStepSerialLoopOk_init hv hrm31 (by omega) (by omega)
    have hget_after : ∀ (fuel : UInt32),
        (!(nodeId < (((arena.setRemapL4 0 nodeId).setRemapL4 1 Algorithm.UNCOMPUTED).stepCellSerialLoop
            1 (arena.remapL4.size.toUInt32 / 5) fuel).cellCount) ||
         (nodeId.toNat < 2147483648 &&
          nodeId.toNat < (((arena.setRemapL4 0 nodeId).setRemapL4 1 Algorithm.UNCOMPUTED).stepCellSerialLoop
            1 (arena.remapL4.size.toUInt32 / 5) fuel).cellStepRes.size)) = true := by
      intro fuel
      have hv2 := arenaValidGraph_stepCellSerialLoop (fuel := fuel) hloop_ok
      have hct2 := arenaValidGraph_cellTable hv2
      by_cases hlt2 : nodeId < (((arena.setRemapL4 0 nodeId).setRemapL4 1 Algorithm.UNCOMPUTED).stepCellSerialLoop
          1 (arena.remapL4.size.toUInt32 / 5) fuel).cellCount
      · have hidx2 := arenaCellIdxOk_of_table hct2 hlt2
        simp only [arenaCellIdxOk, Bool.and_eq_true, decide_eq_true_eq] at hidx2
        simp [hlt2, hidx2.1.1.1.1.1.1.1, hidx2.2]
      · simp [hlt2]
    have hget_after_spec := hget_after ((arena.cellMask + 1) <<< ((3 : UInt32) &&& 31) + 1024)
    apply runJvmRes_map_of_runJvmResFast0 _ 80 _ _ _ rfl
    step_flat_tree f_Algorithm_FlatHashLifeArena_stepCellSerial_prog
    all_goals (simp only [Algorithm.FlatHashLifeArena.stepCellSerial]; close_flat_leaf)

theorem flatHashLifeArena_stepLevel5_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId : UInt32)
    (hb : CellIdxBounds arena nodeId) (hv : arenaValidGraph arena = true) :
    (runJvmRes 110 f_Algorithm_FlatHashLifeArena_stepLevel5_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (arena.stepLevel5 nodeId).1, [(arena.stepLevel5 nodeId).2]) := by
  rcases hb with ⟨h31, hnw, hne, hsw, hse, hlv, hpop, hsr⟩
  by_cases hlt : nodeId < arena.cellCount
  · have hge_f : ¬(arena.cellCount ≤ nodeId) := by
      intro hge; have : nodeId.toNat < arena.cellCount.toNat := hlt
      have : arena.cellCount.toNat ≤ nodeId.toNat := hge; omega
    by_cases hcached : arena.cellStepRes[nodeId.toNat]! = Algorithm.UNCOMPUTED
    · have hne_f : (arena.cellStepRes[nodeId.toNat]! != Algorithm.UNCOMPUTED) = false := by
        simp [hcached, Algorithm.UNCOMPUTED]
      have hq1_ok : (!(nodeId < arena.cellCount) || arenaValidGraph arena) = true := by simp [hv]
      apply runJvmRes_map_of_runJvmResFast0 _ 110 _ _ _ rfl
      (conv => rhs; simp only [Algorithm.FlatHashLifeArena.stepLevel5, hge_f, ↓reduceIte, hne_f, Bool.false_eq_true])
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_stepLevel5_prog
      (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge_f]; exact Bool.false_ne_true)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_stepLevel5_prog
      (conv => lhs; rw [ite_eq_left (by simp [getArenaU32, hcached, Algorithm.UNCOMPUTED])])
      flat_norm_opaque
      flat_step_through "f_Algorithm_FlatHashLifeArena_quadrantNW-Qn1smSk"
      have h1 := quadrantNW_spec (id := nodeId) hv
      generalize arena.quadrantNW nodeId = p1 at h1 ⊢; rcases p1 with ⟨q_nw, a1⟩
      obtain ⟨hv1, hm1, _, _, _⟩ := h1
      have hq2_ok : (!(nodeId < a1.cellCount) || arenaValidGraph a1) = true := by simp [hv1]
      flat_step_through "f_Algorithm_FlatHashLifeArena_quadrantNE-Qn1smSk"
      have h2 := quadrantNE_spec (id := nodeId) hv1
      generalize a1.quadrantNE nodeId = p2 at h2 ⊢; rcases p2 with ⟨q_ne, a2⟩
      obtain ⟨hv2, hm2, _, _, _⟩ := h2
      have hq3_ok : (!(nodeId < a2.cellCount) || arenaValidGraph a2) = true := by simp [hv2]
      flat_step_through "f_Algorithm_FlatHashLifeArena_quadrantSW-Qn1smSk"
      have h3 := quadrantSW_spec (id := nodeId) hv2
      generalize a2.quadrantSW nodeId = p3 at h3 ⊢; rcases p3 with ⟨q_sw, a3⟩
      obtain ⟨hv3, hm3, _, _, _⟩ := h3
      have hq4_ok : (!(nodeId < a3.cellCount) || arenaValidGraph a3) = true := by simp [hv3]
      flat_step_through "f_Algorithm_FlatHashLifeArena_quadrantSE-Qn1smSk"
      have h4 := quadrantSE_spec (id := nodeId) hv3
      generalize a3.quadrantSE nodeId = p4 at h4 ⊢; rcases p4 with ⟨q_se, a4⟩
      obtain ⟨hv4, hm4, _, _, _⟩ := h4
      have hm14 := ((hm1.trans hm2).trans hm3).trans hm4
      have hlt4 : nodeId < a4.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hlt hm14.cellCountLe)
      have hidx4 := arenaCellIdxOk_of_table (arenaValidGraph_cellTable hv4) hlt4
      simp only [arenaCellIdxOk, Bool.and_eq_true, decide_eq_true_eq] at hidx4
      have hsr4 : nodeId.toNat < a4.cellStepRes.size := hidx4.2
      have hl4_4 := arenaValidGraph_l4Table hv4
      have hg5 := stepLevel4_guard_of_table (id := q_nw) hl4_4
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_stepLevel5_prog
      by_cases hov4 : a4.overflow = 0
      · have hov4b : (a4.overflow != 0) = false := by simp [hov4]
        (conv => rhs; simp only [hov4b, Bool.false_eq_true, ↓reduceIte])
        (conv => lhs; rw [ite_eq_left (by rw [u8_sext_beq_zero]; exact beq_iff_eq.mpr hov4)])
        flat_norm_opaque
        flat_step_through "f_Algorithm_FlatHashLifeArena_stepLevel4-Qn1smSk"
        have ⟨hl4_5, hsr_5⟩ := stepLevel4_preserves_l4Table (id := q_nw) hl4_4
        generalize a4.stepLevel4 q_nw = p5 at hl4_5 hsr_5 ⊢; rcases p5 with ⟨r_nw, a5⟩
        have hg6 := stepLevel4_guard_of_table (id := q_ne) hl4_5
        flat_step_through "f_Algorithm_FlatHashLifeArena_stepLevel4-Qn1smSk"
        have ⟨hl4_6, hsr_6⟩ := stepLevel4_preserves_l4Table (id := q_ne) hl4_5
        generalize a5.stepLevel4 q_ne = p6 at hl4_6 hsr_6 ⊢; rcases p6 with ⟨r_ne, a6⟩
        have hg7 := stepLevel4_guard_of_table (id := q_sw) hl4_6
        flat_step_through "f_Algorithm_FlatHashLifeArena_stepLevel4-Qn1smSk"
        have ⟨hl4_7, hsr_7⟩ := stepLevel4_preserves_l4Table (id := q_sw) hl4_6
        generalize a6.stepLevel4 q_sw = p7 at hl4_7 hsr_7 ⊢; rcases p7 with ⟨r_sw, a7⟩
        have hg8 := stepLevel4_guard_of_table (id := q_se) hl4_7
        flat_step_through "f_Algorithm_FlatHashLifeArena_stepLevel4-Qn1smSk"
        have ⟨hl4_8, hsr_8⟩ := stepLevel4_preserves_l4Table (id := q_se) hl4_7
        generalize a7.stepLevel4 q_se = p8 at hl4_8 hsr_8 ⊢; rcases p8 with ⟨r_se, a8⟩
        have hsr8 : nodeId.toNat < a8.cellStepRes.size := by rw [hsr_8, hsr_7, hsr_6, hsr_5]; exact hsr4
        have hsr9 : nodeId.toNat < (a8.internLevel4 r_nw r_ne r_sw r_se).2.cellStepRes.size := by
          have : (a8.internLevel4 r_nw r_ne r_sw r_se).2.cellStepRes.size = a8.cellStepRes.size := by
            unfold Algorithm.FlatHashLifeArena.internLevel4; dsimp +zetaHave only
            repeat' (split <;> try rfl)
          rw [this]; exact hsr8
        clear hv hv1 hv2 hv3 hv4 hm1 hm2 hm3 hm4 hm14 hidx4 hl4_4 hl4_5 hl4_6 hl4_7
        step_flat_tree f_Algorithm_FlatHashLifeArena_stepLevel5_prog
        all_goals close_flat_leaf
      · have hov4b : (a4.overflow != 0) = true := by simp [hov4]
        (conv => rhs; simp only [hov4b, ↓reduceIte])
        (conv => lhs; rw [ite_eq_right (by rw [u8_sext_beq_zero]; simp [hov4])])
        flat_norm_opaque
        flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_stepLevel5_prog
        rfl
    · have hne_t : (arena.cellStepRes[nodeId.toNat]! != Algorithm.UNCOMPUTED) = true := bne_iff_ne.mpr hcached
      apply runJvmRes_map_of_runJvmResFast0 _ 110 _ _ _ rfl
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_stepLevel5_prog
      (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge_f]; exact Bool.false_ne_true)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_stepLevel5_prog
      (conv => lhs; rw [ite_eq_right (by simp [getArenaU32, show (arena.cellStepRes[nodeId.toNat]! == 4294967295) = false from by simpa [Algorithm.UNCOMPUTED] using beq_false_of_ne hcached])])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_stepLevel5_prog
      simp only [Algorithm.FlatHashLifeArena.stepLevel5, hge_f, ↓reduceIte, hne_t, getArenaU32]
  · have hge_t : arena.cellCount ≤ nodeId :=
      UInt32.le_iff_toNat_le.mpr (by have : ¬(nodeId.toNat < arena.cellCount.toNat) := hlt; omega)
    apply runJvmRes_map_of_runJvmResFast0 _ 110 _ _ _ rfl
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_stepLevel5_prog
    (conv => lhs; rw [ite_eq_left (by rw [compareUnsigned_sle']; exact decide_eq_true hge_t)])
    flat_norm_opaque
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_stepLevel5_prog
    simp only [Algorithm.FlatHashLifeArena.stepLevel5, hge_t, ↓reduceIte, Algorithm.UNCOMPUTED]

private theorem u8_sext_beq_one_sb23 (b : UInt8) : (b.toInt8.toInt32.toUInt32 == 1) = (b == 1) := by
  revert b; decide

theorem flatHashLifeArena_copyL4From_equiv (dst src : Algorithm.FlatHashLifeArena)
    (l4Id : UInt32) (copyMemos : Bool)
    (hb : L4IdxBounds src l4Id) (hrm : l4Id.toNat < dst.remapL4.size)
    (hd4 : arenaL4TableOk dst = true) :
    (runJvmRes 120 f_Algorithm_FlatHashLifeArena_copyL4From_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, (.ext (.arenaRef 1))), (2, .i32 l4Id),
        (3, .i32 (if copyMemos then 1 else 0))] [dst, src])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (dst.copyL4From src l4Id copyMemos).1,
        [(dst.copyL4From src l4Id copyMemos).2, src]) := by
  rcases hb with ⟨h31, _, _, _, _, _, _⟩
  by_cases h0 : l4Id = 0
  · apply runJvmRes_map_of_runJvmResFast0 _ 120 _ _ _ rfl
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
    (conv => lhs; rw [ite_eq_left (by simp [h0])])
    flat_norm_opaque
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
    simp only [Algorithm.FlatHashLifeArena.copyL4From, h0, beq_self_eq_true, Bool.true_or, ↓reduceIte]
  · by_cases hge : src.l4Count ≤ l4Id
    · apply runJvmRes_map_of_runJvmResFast0 _ 120 _ _ _ rfl
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
      (conv => lhs; rw [ite_eq_right (by simp [beq_false_of_ne h0])])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
      (conv => lhs; rw [ite_eq_left (by rw [compareUnsigned_sle']; exact decide_eq_true hge)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
      simp only [Algorithm.FlatHashLifeArena.copyL4From, beq_false_of_ne h0, Bool.false_or, ge_iff_le,
        decide_eq_true hge, ↓reduceIte]
    · by_cases hc : dst.remapL4[l4Id.toNat]! = Algorithm.UNCOMPUTED
      · by_cases hov1 : (dst.internLevel4 src.l4Nw[l4Id.toNat]! src.l4Ne[l4Id.toNat]!
            src.l4Sw[l4Id.toNat]! src.l4Se[l4Id.toNat]!).2.overflow = 0
        · obtain ⟨hn31, hnsr, hnhr⟩ := internLevel4_res_bounds (nw := src.l4Nw[l4Id.toNat]!) (ne := src.l4Ne[l4Id.toNat]!)
            (sw := src.l4Sw[l4Id.toNat]!) (se := src.l4Se[l4Id.toNat]!) hd4 hov1
          have hrm_il4 : (dst.internLevel4 src.l4Nw[l4Id.toNat]! src.l4Ne[l4Id.toNat]!
              src.l4Sw[l4Id.toNat]! src.l4Se[l4Id.toNat]!).2.remapL4.size = dst.remapL4.size :=
            congrArg Array.size (internLevel4_remap_eq dst _ _ _ _).1
          apply runJvmRes_map_of_runJvmResFast0 _ 120 _ _ _ rfl
          flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
          (conv => lhs; rw [ite_eq_right (by simp [beq_false_of_ne h0])])
          flat_norm_opaque
          flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
          (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge]; exact Bool.false_ne_true)])
          flat_norm_opaque
          flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
          (conv => lhs; rw [ite_eq_left (by simp [getArenaU32, hc, Algorithm.UNCOMPUTED])])
          flat_norm_opaque
          flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
          (conv => lhs; dsimp only [getArenaU64])
          have hov_cond : ((dst.internLevel4 src.l4Nw[l4Id.toNat]! src.l4Ne[l4Id.toNat]!
              src.l4Sw[l4Id.toNat]! src.l4Se[l4Id.toNat]!).2.overflow.toInt8.toInt32.toUInt32 == 0) = true := by
            rw [u8_sext_beq_zero]; exact beq_iff_eq.mpr hov1
          (conv => lhs; simp only [hov_cond, ↓reduceIte])
          flat_norm_opaque
          (conv => rhs; simp only [Algorithm.FlatHashLifeArena.copyL4From, beq_false_of_ne h0, Bool.false_or, ge_iff_le,
            hge, decide_false, Bool.false_eq_true, hc, bne_self_eq_false, hov1, ↓reduceIte, Algorithm.UNCOMPUTED])
          generalize dst.internLevel4 src.l4Nw[l4Id.toNat]! src.l4Ne[l4Id.toNat]!
            src.l4Sw[l4Id.toNat]! src.l4Se[l4Id.toNat]! = p1 at hn31 hnsr hnhr hrm_il4 ⊢
          rcases p1 with ⟨newId, a1⟩
          dsimp only at hn31 hnsr hnhr hrm_il4
          flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
          cases copyMemos
          · (conv => lhs; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true])
            flat_norm_opaque
            flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          · (conv => lhs; simp only [↓reduceIte, show ((1 : UInt32) == 0) = false from rfl, Bool.false_eq_true])
            flat_norm_opaque
            flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
            by_cases hhr : src.l4HasRes[l4Id.toNat]! = 1
            · have hhr_cond : (src.l4HasRes[l4Id.toNat]!.toInt8.toInt32.toUInt32 == 1) = true := by
                rw [u8_sext_beq_one_sb23]; exact beq_iff_eq.mpr hhr
              (conv => lhs; dsimp only [getArenaU8]; simp only [hhr_cond, Bool.not_true, Bool.false_eq_true, ↓reduceIte])
              flat_norm_opaque
              have hset_ok : ((newId.toNat < 2147483648 && newId.toNat < a1.l4StepRes.size) &&
                  newId.toNat < a1.l4HasRes.size) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hn31, hnsr⟩, hnhr⟩
              have hrm_sr : (a1.setL4StepRes newId (getArenaU64 src ArenaU64Field.l4StepRes)[l4Id.toNat]!).remapL4.size =
                  dst.remapL4.size := by
                simpa [Algorithm.FlatHashLifeArena.setL4StepRes, getArenaU64] using hrm_il4
              have hrm_ok : (l4Id.toNat < 2147483648 &&
                  l4Id.toNat < (a1.setL4StepRes newId (getArenaU64 src ArenaU64Field.l4StepRes)[l4Id.toNat]!).remapL4.size) =
                  true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h31, by rw [hrm_sr]; exact hrm⟩
              flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
              simp only [Bool.true_and, hhr, beq_self_eq_true, ↓reduceIte, getArenaU64]
            · have hhr_cond : (src.l4HasRes[l4Id.toNat]!.toInt8.toInt32.toUInt32 == 1) = false := by
                rw [u8_sext_beq_one_sb23]; exact beq_false_of_ne hhr
              (conv => lhs; dsimp only [getArenaU8]; simp only [hhr_cond, Bool.not_false, ↓reduceIte])
              flat_norm_opaque
              flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
              simp only [Bool.true_and, beq_false_of_ne hhr, Bool.false_eq_true, ↓reduceIte]
        · apply runJvmRes_map_of_runJvmResFast0 _ 120 _ _ _ rfl
          flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
          (conv => lhs; rw [ite_eq_right (by simp [beq_false_of_ne h0])])
          flat_norm_opaque
          flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
          (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge]; exact Bool.false_ne_true)])
          flat_norm_opaque
          flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
          (conv => lhs; rw [ite_eq_left (by simp [getArenaU32, hc, Algorithm.UNCOMPUTED])])
          flat_norm_opaque
          flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
          (conv => lhs; rw [ite_eq_right (by dsimp only [getArenaU64]; rw [u8_sext_beq_zero]; simp [hov1])])
          flat_norm_opaque
          flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
          simp only [Algorithm.FlatHashLifeArena.copyL4From, beq_false_of_ne h0, Bool.false_or, ge_iff_le,
            hge, decide_false, Bool.false_eq_true, hc, bne_self_eq_false, bne_iff_ne.mpr hov1, ↓reduceIte,
            getArenaU64, Algorithm.UNCOMPUTED]
      · apply runJvmRes_map_of_runJvmResFast0 _ 120 _ _ _ rfl
        flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
        (conv => lhs; rw [ite_eq_right (by simp [beq_false_of_ne h0])])
        flat_norm_opaque
        flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
        (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge]; exact Bool.false_ne_true)])
        flat_norm_opaque
        flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
        (conv => lhs; rw [ite_eq_right (by simp [getArenaU32, show (dst.remapL4[l4Id.toNat]! == 4294967295) = false from by simpa [Algorithm.UNCOMPUTED] using beq_false_of_ne hc])])
        flat_norm_opaque
        flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_copyL4From_prog
        simp only [Algorithm.FlatHashLifeArena.copyL4From, beq_false_of_ne h0, Bool.false_or, ge_iff_le,
          hge, decide_false, Bool.false_eq_true, bne_iff_ne.mpr hc, ↓reduceIte, getArenaU32]


end Algorithm.JvmVerification

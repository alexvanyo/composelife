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


import proofs.JvmEquiv.SubBatch23

namespace Algorithm.JvmVerification
open Algorithm.JvmBytecode

theorem flatHashLifeArena_expandLevel4Centered_equiv (arena : Algorithm.FlatHashLifeArena) (l4Id : UInt32)
    (hb : L4IdxBounds arena l4Id) :
    (runJvmRes 200 f_Algorithm_FlatHashLifeArena_expandLevel4Centered_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 l4Id)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (arena.expandLevel4Centered l4Id).1, [(arena.expandLevel4Centered l4Id).2]) := by
  rcases hb with ⟨_, _, _, _, _, _, _⟩
  apply runJvmRes_map_of_runJvmResFast0 _ 200 _ _ _ rfl
  step_flat_tree f_Algorithm_FlatHashLifeArena_expandLevel4Centered_prog
  all_goals (simp only [Algorithm.FlatHashLifeArena.expandLevel4Centered]; close_flat_leaf)

set_option maxHeartbeats 800000 in
theorem flatHashLifeArena_centeredSubnode_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId : UInt32)
    (hb : CellChildrenBounds arena nodeId) :
    (runJvmRes 200 f_Algorithm_FlatHashLifeArena_centeredSubnode_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (arena.centeredSubnode nodeId).1, [(arena.centeredSubnode nodeId).2]) := by
  rcases hb with ⟨⟨_, _, _, _, _, _, -, -⟩, ⟨_, -, -, -, _, -, -⟩, ⟨_, -, -, _, -, -, -⟩,
    ⟨_, -, _, -, -, -, -⟩, ⟨_, _, -, -, -, -, -⟩, ⟨_, -, -, -, _, -, -, -⟩, ⟨_, -, -, _, -, -, -, -⟩,
    ⟨_, -, _, -, -, -, -, -⟩, ⟨_, _, -, -, -, -, -, -⟩⟩
  apply runJvmRes_map_of_runJvmResFast0 _ 200 _ _ _ rfl
  step_flat_tree f_Algorithm_FlatHashLifeArena_centeredSubnode_prog
  all_goals (simp only [Algorithm.FlatHashLifeArena.centeredSubnode]; close_flat_leaf)

set_option maxHeartbeats 800000 in
theorem flatHashLifeArena_centeredHorizontal_equiv (arena : Algorithm.FlatHashLifeArena) (wId eId : UInt32)
    (hbw : CellChildrenBounds arena wId) (hbe : CellChildrenBounds arena eId) :
    (runJvmRes 200 f_Algorithm_FlatHashLifeArena_centeredHorizontal_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 wId), (2, .i32 eId)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (arena.centeredHorizontal wId eId).1, [(arena.centeredHorizontal wId eId).2]) := by
  rcases hbw with ⟨⟨_, -, _, -, _, _, -, -⟩, -, ⟨_, -, -, -, _, -, -⟩,
    -, ⟨_, -, _, -, -, -, -⟩, -, ⟨_, -, -, -, _, -, -, -⟩,
    -, ⟨_, -, _, -, -, -, -, -⟩⟩
  rcases hbe with ⟨⟨_, _, -, _, -, -, -, -⟩, ⟨_, -, -, _, -, -, -⟩, -,
    ⟨_, _, -, -, -, -, -⟩, -, ⟨_, -, -, _, -, -, -, -⟩, -,
    ⟨_, _, -, -, -, -, -, -⟩, -⟩
  apply runJvmRes_map_of_runJvmResFast0 _ 200 _ _ _ rfl
  step_flat_tree f_Algorithm_FlatHashLifeArena_centeredHorizontal_prog
  all_goals (simp only [Algorithm.FlatHashLifeArena.centeredHorizontal]; close_flat_leaf)

set_option maxHeartbeats 800000 in
theorem flatHashLifeArena_centeredVertical_equiv (arena : Algorithm.FlatHashLifeArena) (nId sId : UInt32)
    (hbn : CellChildrenBounds arena nId) (hbs : CellChildrenBounds arena sId) :
    (runJvmRes 200 f_Algorithm_FlatHashLifeArena_centeredVertical_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nId), (2, .i32 sId)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (arena.centeredVertical nId sId).1, [(arena.centeredVertical nId sId).2]) := by
  rcases hbn with ⟨⟨_, -, -, _, _, _, -, -⟩, -, -,
    ⟨_, -, -, -, _, -, -⟩, ⟨_, -, -, _, -, -, -⟩, -, -,
    ⟨_, -, -, -, _, -, -, -⟩, ⟨_, -, -, _, -, -, -, -⟩⟩
  rcases hbs with ⟨⟨_, _, _, -, -, -, -, -⟩, ⟨_, -, _, -, -, -, -⟩, ⟨_, _, -, -, -, -, -⟩,
    -, -, ⟨_, -, _, -, -, -, -, -⟩, ⟨_, _, -, -, -, -, -, -⟩,
    -, -⟩
  apply runJvmRes_map_of_runJvmResFast0 _ 200 _ _ _ rfl
  step_flat_tree f_Algorithm_FlatHashLifeArena_centeredVertical_prog
  all_goals (simp only [Algorithm.FlatHashLifeArena.centeredVertical]; close_flat_leaf)

set_option maxHeartbeats 800000 in
theorem flatHashLifeArena_centeredSubSubnode_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId : UInt32)
    (hb : CellGrandchildrenBounds arena nodeId) :
    (runJvmRes 200 f_Algorithm_FlatHashLifeArena_centeredSubSubnode_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (arena.centeredSubSubnode nodeId).1, [(arena.centeredSubSubnode nodeId).2]) := by
  dsimp only [CellGrandchildrenBounds, CellChildrenBounds, CellIdxBounds, L4IdxBounds] at hb
  rcases hb with ⟨⟨⟨_, _, _, _, _, _, -, -⟩, -, -, -, -,
    ⟨_, -, -, -, _, -, -, -⟩, ⟨_, -, -, _, -, -, -, -⟩,
    ⟨_, -, _, -, -, -, -, -⟩, ⟨_, _, -, -, -, -, -, -⟩⟩,
    ⟨_, -, -, -, _, -, -⟩, ⟨_, -, -, _, -, -, -⟩,
    ⟨_, -, _, -, -, -, -⟩, ⟨_, _, -, -, -, -, -⟩,
    ⟨-, -, -, -, _, -, -, -⟩, ⟨-, -, -, _, -, -, -, -⟩,
    ⟨-, -, _, -, -, -, -, -⟩, ⟨-, _, -, -, -, -, -, -⟩,
    -, -, -, -, -, -, -, -⟩
  apply runJvmRes_map_of_runJvmResFast0 _ 200 _ _ _ rfl
  step_flat_tree f_Algorithm_FlatHashLifeArena_centeredSubSubnode_prog
  all_goals (simp only [Algorithm.FlatHashLifeArena.centeredSubSubnode]; close_flat_leaf)

theorem flatHashLifeArena_expandCentered_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId : UInt32)
    (hb : CellIdxBounds arena nodeId) :
    (runJvmRes 300 f_Algorithm_FlatHashLifeArena_expandCentered_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (arena.expandCentered nodeId).1, [(arena.expandCentered nodeId).2]) := by
  rcases hb with ⟨_, _, _, _, _, _, _, _⟩
  apply runJvmRes_map_of_runJvmResFast0 _ 300 _ _ _ rfl
  step_flat_tree f_Algorithm_FlatHashLifeArena_expandCentered_prog
  all_goals (simp only [Algorithm.FlatHashLifeArena.expandCentered, Algorithm.emptyNodeForLevel]; close_flat_leaf)

theorem getRemapCell_guard_of_lt31 {a : Algorithm.FlatHashLifeArena} (h : a.remapCell.size < 2147483648)
    (id : UInt32) :
    (!(id < a.remapCell.size.toUInt32) || (id.toNat < 2147483648 && id.toNat < a.remapCell.size)) = true := by
  have hto : a.remapCell.size.toUInt32.toNat = a.remapCell.size := by
    simp only [Nat.toUInt32]; exact Nat.mod_eq_of_lt (by omega)
  by_cases hlt : id < a.remapCell.size.toUInt32
  · have hlt' : id.toNat < a.remapCell.size := by
      have : id.toNat < a.remapCell.size.toUInt32.toNat := hlt; omega
    simp [hlt, hlt', Nat.lt_trans hlt' h]
  · simp [hlt]

private theorem copyL4From_cellStepRes_size (dst src : Algorithm.FlatHashLifeArena)
    (l4Id : UInt32) (copyMemos : Bool) :
    (dst.copyL4From src l4Id copyMemos).2.cellStepRes.size = dst.cellStepRes.size := by
  unfold Algorithm.FlatHashLifeArena.copyL4From
  dsimp +zetaHave only
  split
  · rfl
  · split
    · rfl
    · have hsz : (dst.internLevel4 src.l4Nw[l4Id.toNat]! src.l4Ne[l4Id.toNat]!
          src.l4Sw[l4Id.toNat]! src.l4Se[l4Id.toNat]!).2.cellStepRes.size = dst.cellStepRes.size := by
        unfold Algorithm.FlatHashLifeArena.internLevel4
        dsimp +zetaHave only; repeat' (split <;> try rfl)
      split
      · exact hsz
      · split
        · simpa [Algorithm.FlatHashLifeArena.setL4StepRes, Algorithm.FlatHashLifeArena.setRemapL4] using hsz
        · simpa [Algorithm.FlatHashLifeArena.setRemapL4] using hsz

theorem cellIdx_of_valid_mono {a b : Algorithm.FlatHashLifeArena} {id : UInt32}
    (hv : arenaValidGraph b = true) (hm : ArenaCellMono a b) (hlt : id < a.cellCount) :
    id.toNat < 2147483648 ∧ id.toNat < b.cellNw.size ∧ id.toNat < b.cellNe.size ∧
    id.toNat < b.cellSw.size ∧ id.toNat < b.cellSe.size ∧ id.toNat < b.cellLevel.size := by
  have hlt' : id < b.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hlt hm.cellCountLe)
  have hidx := arenaCellIdxOk_of_table (arenaValidGraph_cellTable hv) hlt'
  simp only [arenaCellIdxOk, Bool.and_eq_true, decide_eq_true_eq] at hidx
  exact ⟨hidx.1.1.1.1.1.1.1, hidx.1.1.1.1.1.1.2, hidx.1.1.1.1.1.2, hidx.1.1.1.1.2, hidx.1.1.1.2, hidx.1.1.2⟩

private theorem sb23b_add_1 (a : UInt32) : (a + 1).toNat = (a.toNat + 1) % 4294967296 := UInt32.toNat_add a 1
private theorem sb23b_add_2 (a : UInt32) : (a + 2).toNat = (a.toNat + 2) % 4294967296 := UInt32.toNat_add a 2
private theorem sb23b_add_3 (a : UInt32) : (a + 3).toNat = (a.toNat + 3) % 4294967296 := UInt32.toNat_add a 3
private theorem sb23b_add_4 (a : UInt32) : (a + 4).toNat = (a.toNat + 4) % 4294967296 := UInt32.toNat_add a 4

set_option maxHeartbeats 1200000 in
theorem flatHashLifeArena_expandFrame_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId base : UInt32)
    (hv : arenaValidGraph arena = true)
    (hlvl : nodeId < arena.cellCount → 5 < arena.cellLevel[nodeId.toNat]!)
    (hbase : arenaFrameBaseOk arena base = true) :
    (runJvmRes 300 f_Algorithm_FlatHashLifeArena_expandFrame_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId), (2, .i32 base)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.unit, [arena.expandFrame nodeId base]) := by
  by_cases hlt : nodeId < arena.cellCount
  · have hge_f : ¬(arena.cellCount ≤ nodeId) := by
      intro hge; have : nodeId.toNat < arena.cellCount.toNat := hlt
      have : arena.cellCount.toNat ≤ nodeId.toNat := hge; omega
    have hgt5 := hlvl hlt
    have hne5 : arena.cellLevel[nodeId.toNat]! ≠ 5 := by
      intro h5; rw [h5] at hgt5; exact Nat.lt_irrefl 5 hgt5
    have ⟨_, _, hk⟩ := arenaValidGraph_node_kids hv hlt
    obtain ⟨k1, k2, k3, k4, l1, l2, l3, l4, _⟩ := hk hne5
    have ⟨h31, hnw0, _, _, _, _⟩ := cellIdx_of_valid_mono hv (ArenaCellMono.refl arena) hlt
    simp only [arenaFrameBaseOk, Bool.and_eq_true, decide_eq_true_eq] at hbase
    rcases hbase with ⟨⟨⟨⟨⟨⟨⟨hb1_31, hb1_sz⟩, hb2_31⟩, hb2_sz⟩, hb3_31⟩, hb3_sz⟩, hb4_31⟩, hb4_sz⟩
    apply runJvmRes_map_of_runJvmResFast0 _ 300 _ _ _ rfl
    (conv => rhs; simp only [Algorithm.FlatHashLifeArena.expandFrame, hge_f, ↓reduceIte])
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_expandFrame_prog
    (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge_f]; exact Bool.false_ne_true)])
    flat_norm_opaque
    have hg1 := arenaValidGraph_centeredSubnodeOk (nodeId := arena.cellNw[nodeId.toNat]!) hv
    flat_step_through "f_Algorithm_FlatHashLifeArena_centeredSubnode-Qn1smSk"
    (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
    have h1 := centeredSubnode_spec (id := arena.cellNw[nodeId.toNat]!) hv
    generalize arena.centeredSubnode arena.cellNw[nodeId.toNat]! = p1 at h1 ⊢; rcases p1 with ⟨n00, a1⟩
    obtain ⟨hv1, hm1, r11, _, _⟩ := h1
    have ⟨_, hnw1s, hne1s, _, _, _⟩ := cellIdx_of_valid_mono hv1 hm1 hlt
    have hnw1 : a1.cellNw[nodeId.toNat]! = arena.cellNw[nodeId.toNat]! := hm1.cellNwEq nodeId.toNat hlt
    have hne1 : a1.cellNe[nodeId.toNat]! = arena.cellNe[nodeId.toNat]! := hm1.cellNeEq nodeId.toNat hlt
    have hg2 := arenaValidGraph_centeredHorizOk (wId := a1.cellNw[nodeId.toNat]!) (eId := a1.cellNe[nodeId.toNat]!) hv1
      (fun _ _ => by rw [hnw1, hne1, hm1.lvlEq k1, hm1.lvlEq k2, l1, l2])
    flat_step_through "f_Algorithm_FlatHashLifeArena_centeredHorizontal-BltQuoY"
    (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
    have h2 := centeredHorizontal_spec (wId := a1.cellNw[nodeId.toNat]!) (eId := a1.cellNe[nodeId.toNat]!) hv1
      (fun _ _ => by rw [hnw1, hne1, hm1.lvlEq k1, hm1.lvlEq k2, l1, l2])
    generalize a1.centeredHorizontal a1.cellNw[nodeId.toNat]! a1.cellNe[nodeId.toNat]! = p2 at h2 ⊢; rcases p2 with ⟨n01, a2⟩
    obtain ⟨hv2, hm2, r21, _, _⟩ := h2
    have hm12 := hm1.trans hm2
    have ⟨_, _, hne2s, _, _, _⟩ := cellIdx_of_valid_mono hv2 hm12 hlt
    have hg3 := arenaValidGraph_centeredSubnodeOk (nodeId := a2.cellNe[nodeId.toNat]!) hv2
    flat_step_through "f_Algorithm_FlatHashLifeArena_centeredSubnode-Qn1smSk"
    (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
    have h3 := centeredSubnode_spec (id := a2.cellNe[nodeId.toNat]!) hv2
    generalize a2.centeredSubnode a2.cellNe[nodeId.toNat]! = p3 at h3 ⊢; rcases p3 with ⟨n02, a3⟩
    obtain ⟨hv3, hm3, r31, _, _⟩ := h3
    have hm13 := hm12.trans hm3
    have ⟨_, hnw3s, _, hsw3s, _, _⟩ := cellIdx_of_valid_mono hv3 hm13 hlt
    have hnw3 : a3.cellNw[nodeId.toNat]! = arena.cellNw[nodeId.toNat]! := hm13.cellNwEq nodeId.toNat hlt
    have hsw3 : a3.cellSw[nodeId.toNat]! = arena.cellSw[nodeId.toNat]! := hm13.cellSwEq nodeId.toNat hlt
    have hg4 := arenaValidGraph_centeredVertOk (nId := a3.cellNw[nodeId.toNat]!) (sId := a3.cellSw[nodeId.toNat]!) hv3
      (fun _ _ => by rw [hnw3, hsw3, hm13.lvlEq k1, hm13.lvlEq k3, l1, l3])
    flat_step_through "f_Algorithm_FlatHashLifeArena_centeredVertical-BltQuoY"
    (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
    have h4 := centeredVertical_spec (nId := a3.cellNw[nodeId.toNat]!) (sId := a3.cellSw[nodeId.toNat]!) hv3
      (fun _ _ => by rw [hnw3, hsw3, hm13.lvlEq k1, hm13.lvlEq k3, l1, l3])
    generalize a3.centeredVertical a3.cellNw[nodeId.toNat]! a3.cellSw[nodeId.toNat]! = p4 at h4 ⊢; rcases p4 with ⟨n10, a4⟩
    obtain ⟨hv4, hm4, r41, _, _⟩ := h4
    have hm14 := hm13.trans hm4
    have hg5 := arenaValidGraph_centeredSubSubnodeOk (nodeId := nodeId) hv4 (fun _ => by rw [hm14.lvlEq hlt]; exact hne5)
    flat_step_through "f_Algorithm_FlatHashLifeArena_centeredSubSubnode-Qn1smSk"
    (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
    have h5 := centeredSubSubnode_spec (id := nodeId) hv4 (fun _ => by rw [hm14.lvlEq hlt]; exact hne5)
    generalize a4.centeredSubSubnode nodeId = p5 at h5 ⊢; rcases p5 with ⟨n11, a5⟩
    obtain ⟨hv5, hm5, r51, _, _⟩ := h5
    have hm15 := hm14.trans hm5
    have ⟨_, _, hne5s, _, hse5s, _⟩ := cellIdx_of_valid_mono hv5 hm15 hlt
    have hne5' : a5.cellNe[nodeId.toNat]! = arena.cellNe[nodeId.toNat]! := hm15.cellNeEq nodeId.toNat hlt
    have hse5' : a5.cellSe[nodeId.toNat]! = arena.cellSe[nodeId.toNat]! := hm15.cellSeEq nodeId.toNat hlt
    have hg6 := arenaValidGraph_centeredVertOk (nId := a5.cellNe[nodeId.toNat]!) (sId := a5.cellSe[nodeId.toNat]!) hv5
      (fun _ _ => by rw [hne5', hse5', hm15.lvlEq k2, hm15.lvlEq k4, l2, l4])
    flat_step_through "f_Algorithm_FlatHashLifeArena_centeredVertical-BltQuoY"
    (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
    have h6 := centeredVertical_spec (nId := a5.cellNe[nodeId.toNat]!) (sId := a5.cellSe[nodeId.toNat]!) hv5
      (fun _ _ => by rw [hne5', hse5', hm15.lvlEq k2, hm15.lvlEq k4, l2, l4])
    generalize a5.centeredVertical a5.cellNe[nodeId.toNat]! a5.cellSe[nodeId.toNat]! = p6 at h6 ⊢; rcases p6 with ⟨n12, a6⟩
    obtain ⟨hv6, hm6, r61, _, _⟩ := h6
    have hm16 := hm15.trans hm6
    have ⟨_, _, _, hsw6s, _, _⟩ := cellIdx_of_valid_mono hv6 hm16 hlt
    have hg7 := arenaValidGraph_centeredSubnodeOk (nodeId := a6.cellSw[nodeId.toNat]!) hv6
    flat_step_through "f_Algorithm_FlatHashLifeArena_centeredSubnode-Qn1smSk"
    (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
    have h7 := centeredSubnode_spec (id := a6.cellSw[nodeId.toNat]!) hv6
    generalize a6.centeredSubnode a6.cellSw[nodeId.toNat]! = p7 at h7 ⊢; rcases p7 with ⟨n20, a7⟩
    obtain ⟨hv7, hm7, r71, _, _⟩ := h7
    have hm17 := hm16.trans hm7
    have ⟨_, _, _, hsw7s, hse7s, _⟩ := cellIdx_of_valid_mono hv7 hm17 hlt
    have hsw7 : a7.cellSw[nodeId.toNat]! = arena.cellSw[nodeId.toNat]! := hm17.cellSwEq nodeId.toNat hlt
    have hse7 : a7.cellSe[nodeId.toNat]! = arena.cellSe[nodeId.toNat]! := hm17.cellSeEq nodeId.toNat hlt
    have hg8 := arenaValidGraph_centeredHorizOk (wId := a7.cellSw[nodeId.toNat]!) (eId := a7.cellSe[nodeId.toNat]!) hv7
      (fun _ _ => by rw [hsw7, hse7, hm17.lvlEq k3, hm17.lvlEq k4, l3, l4])
    flat_step_through "f_Algorithm_FlatHashLifeArena_centeredHorizontal-BltQuoY"
    (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
    have h8 := centeredHorizontal_spec (wId := a7.cellSw[nodeId.toNat]!) (eId := a7.cellSe[nodeId.toNat]!) hv7
      (fun _ _ => by rw [hsw7, hse7, hm17.lvlEq k3, hm17.lvlEq k4, l3, l4])
    generalize a7.centeredHorizontal a7.cellSw[nodeId.toNat]! a7.cellSe[nodeId.toNat]! = p8 at h8 ⊢; rcases p8 with ⟨n21, a8⟩
    obtain ⟨hv8, hm8, r81, _, _⟩ := h8
    have hm18 := hm17.trans hm8
    have ⟨_, _, _, _, hse8s, _⟩ := cellIdx_of_valid_mono hv8 hm18 hlt
    have hg9 := arenaValidGraph_centeredSubnodeOk (nodeId := a8.cellSe[nodeId.toNat]!) hv8
    flat_step_through "f_Algorithm_FlatHashLifeArena_centeredSubnode-Qn1smSk"
    (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
    have h9 := centeredSubnode_spec (id := a8.cellSe[nodeId.toNat]!) hv8
    generalize a8.centeredSubnode a8.cellSe[nodeId.toNat]! = p9 at h9 ⊢; rcases p9 with ⟨n22, a9⟩
    obtain ⟨hv9, hm9, r91, _, _⟩ := h9
    have hm19 := hm18.trans hm9
    have ⟨_, _, _, _, _, hlv9s⟩ := cellIdx_of_valid_mono hv9 hm19 hlt
    have hr9 : a9.remapL4.size = arena.remapL4.size := by
      rw [r91, r81, r71, r61, r51, r41, r31, r21, r11]
    have hb1_sz9 : (base + 1).toNat < a9.remapL4.size := by rw [hr9]; exact hb1_sz
    have hb2_sz9 : (base + 2).toNat < a9.remapL4.size := by rw [hr9]; exact hb2_sz
    have hb3_sz9 : (base + 3).toNat < a9.remapL4.size := by rw [hr9]; exact hb3_sz
    have hb4_sz9 : (base + 4).toNat < a9.remapL4.size := by rw [hr9]; exact hb4_sz
    have hrm_b4 :
        ((((a9.internCellNode (a9.cellLevel[nodeId.toNat]! - 1) n00 n01 n10 n11).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n01 n02 n11 n12).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n10 n11 n20 n21).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n11 n12 n21 n22).2.remapL4.size = a9.remapL4.size := by
      rw [internCellNode_size_remapL4, internCellNode_size_remapL4,
          internCellNode_size_remapL4, internCellNode_size_remapL4]
    have hb1_b4 : (base + 1).toNat <
        ((((a9.internCellNode (a9.cellLevel[nodeId.toNat]! - 1) n00 n01 n10 n11).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n01 n02 n11 n12).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n10 n11 n20 n21).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n11 n12 n21 n22).2.remapL4.size := by rw [hrm_b4]; exact hb1_sz9
    have hb2_b4 : (base + 2).toNat <
        ((((a9.internCellNode (a9.cellLevel[nodeId.toNat]! - 1) n00 n01 n10 n11).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n01 n02 n11 n12).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n10 n11 n20 n21).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n11 n12 n21 n22).2.remapL4.size := by rw [hrm_b4]; exact hb2_sz9
    have hb3_b4 : (base + 3).toNat <
        ((((a9.internCellNode (a9.cellLevel[nodeId.toNat]! - 1) n00 n01 n10 n11).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n01 n02 n11 n12).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n10 n11 n20 n21).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n11 n12 n21 n22).2.remapL4.size := by rw [hrm_b4]; exact hb3_sz9
    have hb4_b4 : (base + 4).toNat <
        ((((a9.internCellNode (a9.cellLevel[nodeId.toNat]! - 1) n00 n01 n10 n11).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n01 n02 n11 n12).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n10 n11 n20 n21).2.internCellNode
            (a9.cellLevel[nodeId.toNat]! - 1) n11 n12 n21 n22).2.remapL4.size := by rw [hrm_b4]; exact hb4_sz9
    clear hv hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9
      hm12 hm13 hm14 hm15 hm16 hm17 hm18 hm19 hlvl hk
      hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hrm_b4
    simp only [sb23b_add_1, sb23b_add_2, sb23b_add_3, sb23b_add_4] at hb1_31 hb2_31 hb3_31 hb4_31 hb1_b4 hb2_b4 hb3_b4 hb4_b4 hb1_sz9 hb2_sz9 hb3_sz9 hb4_sz9
    step_flat_tree f_Algorithm_FlatHashLifeArena_expandFrame_prog
    all_goals close_flat_leaf
  · have hge_t : arena.cellCount ≤ nodeId :=
      UInt32.le_iff_toNat_le.mpr (by have : ¬(nodeId.toNat < arena.cellCount.toNat) := hlt; omega)
    clear hv hlvl hbase
    apply runJvmRes_map_of_runJvmResFast0 _ 300 _ _ _ rfl
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_expandFrame_prog
    (conv => lhs; rw [ite_eq_left (by rw [compareUnsigned_sle']; exact decide_eq_true hge_t)])
    flat_norm_opaque
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_expandFrame_prog
    simp only [Algorithm.FlatHashLifeArena.expandFrame, hge_t, ↓reduceIte]


end Algorithm.JvmVerification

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

private theorem shift_and_63_16_f : (((16 : UInt32) &&& 63).toUInt64) = 16 := rfl
private theorem shift_and_63_32_f : (((32 : UInt32) &&& 63).toUInt64) = 32 := rfl
private theorem shift_and_63_48_f : (((48 : UInt32) &&& 63).toUInt64) = 48 := rfl

theorem centeredSubnodeLevel4_jvm_fold (a b c d : UInt64) :
    (((a >>> ((48 : UInt32) &&& 63).toUInt64).toUInt32 &&& 65535).toUInt64 |||
      ((b >>> ((32 : UInt32) &&& 63).toUInt64).toUInt32 &&& 65535).toUInt64 <<< ((16 : UInt32) &&& 63).toUInt64 |||
      ((c >>> ((16 : UInt32) &&& 63).toUInt64).toUInt32 &&& 65535).toUInt64 <<< ((32 : UInt32) &&& 63).toUInt64 |||
      (d.toUInt32 &&& 65535).toUInt64 <<< ((48 : UInt32) &&& 63).toUInt64) =
    Algorithm.centeredSubnodeLevel4 a b c d := by
  simp only [Algorithm.centeredSubnodeLevel4, shift_and_63_16_f, shift_and_63_32_f, shift_and_63_48_f]

private theorem l4IdxBounds_of_valid {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (hv : arenaValidGraph a = true) (hlt : id < a.l4Count) :
    L4IdxBounds a id := by
  have h := arenaL4IdxOk_of_table (arenaValidGraph_l4Table hv) hlt
  simp only [arenaL4IdxOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

set_option maxHeartbeats 1200000 in
theorem flatHashLifeArena_quadrantNW_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId : UInt32)
    (hv : arenaValidGraph arena = true) :
    (runJvmRes 500 f_Algorithm_FlatHashLifeArena_quadrantNW_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (arena.quadrantNW nodeId).1, [(arena.quadrantNW nodeId).2]) := by
  by_cases hlt : nodeId < arena.cellCount
  · have hge_f : ¬(arena.cellCount ≤ nodeId) := by
      intro hge; have : nodeId.toNat < arena.cellCount.toNat := hlt
      have : arena.cellCount.toNat ≤ nodeId.toNat := hge; omega
    have ⟨h31, hnw, hne, hsw, hse, hlv⟩ := cellIdx_of_valid_mono hv (ArenaCellMono.refl arena) hlt
    have ⟨_, hkids5, hkidsgt⟩ := arenaValidGraph_node_kids hv hlt
    by_cases h5 : arena.cellLevel[nodeId.toNat]! = 5
    · obtain ⟨k1, k2, k3, k4, _⟩ := hkids5 h5
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k1
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k2
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k3
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k4
      clear hkids5 hkidsgt
      apply runJvmRes_map_of_runJvmResFast0 _ 500 _ _ _ rfl
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantNW_prog
      (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge_f]; exact Bool.false_ne_true)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantNW_prog
      (conv => lhs; rw [ite_eq_left (by dsimp only [getArenaU8]; rw [u8_sext_beq_five, h5]; decide)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantNW_prog
      try (repeat rw [centeredSubnodeLevel4_jvm_fold])
      simp only [Algorithm.FlatHashLifeArena.quadrantNW, hge_f, h5, beq_self_eq_true, ↓reduceIte]
      close_flat_leaf
    · obtain ⟨k1, k2, k3, k4, l1, l2, l3, l4, _⟩ := hkidsgt h5
      have h5b : (arena.cellLevel[nodeId.toNat]! == 5) = false := beq_false_of_ne h5
      apply runJvmRes_map_of_runJvmResFast0 _ 500 _ _ _ rfl
      (conv => rhs; simp only [Algorithm.FlatHashLifeArena.quadrantNW, hge_f, ↓reduceIte, h5b, Bool.false_eq_true])
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantNW_prog
      (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge_f]; exact Bool.false_ne_true)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantNW_prog
      (conv => lhs; rw [ite_eq_right (by dsimp only [getArenaU8]; rw [u8_sext_beq_five, h5b]; decide)])
      flat_norm_opaque
      have hg1 := arenaValidGraph_centeredSubnodeOk (nodeId := arena.cellNw[nodeId.toNat]!) hv
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredSubnode-Qn1smSk"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h1 := centeredSubnode_spec (id := arena.cellNw[nodeId.toNat]!) hv
      generalize arena.centeredSubnode arena.cellNw[nodeId.toNat]! = p1 at h1 ⊢; rcases p1 with ⟨n00, a1⟩
      obtain ⟨hv1, hm1, _, _, _⟩ := h1
      have hg2 := arenaValidGraph_centeredHorizOk (wId := arena.cellNw[nodeId.toNat]!) (eId := arena.cellNe[nodeId.toNat]!) hv1
        (fun _ _ => by rw [hm1.lvlEq k1, hm1.lvlEq k2, l1, l2])
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredHorizontal-BltQuoY"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h2 := centeredHorizontal_spec (wId := arena.cellNw[nodeId.toNat]!) (eId := arena.cellNe[nodeId.toNat]!) hv1
        (fun _ _ => by rw [hm1.lvlEq k1, hm1.lvlEq k2, l1, l2])
      generalize a1.centeredHorizontal arena.cellNw[nodeId.toNat]! arena.cellNe[nodeId.toNat]! = p2 at h2 ⊢; rcases p2 with ⟨n01, a2⟩
      obtain ⟨hv2, hm2, _, _, _⟩ := h2
      have hm12 := hm1.trans hm2
      have hg3 := arenaValidGraph_centeredVertOk (nId := arena.cellNw[nodeId.toNat]!) (sId := arena.cellSw[nodeId.toNat]!) hv2
        (fun _ _ => by rw [hm12.lvlEq k1, hm12.lvlEq k3, l1, l3])
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredVertical-BltQuoY"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h3 := centeredVertical_spec (nId := arena.cellNw[nodeId.toNat]!) (sId := arena.cellSw[nodeId.toNat]!) hv2
        (fun _ _ => by rw [hm12.lvlEq k1, hm12.lvlEq k3, l1, l3])
      generalize a2.centeredVertical arena.cellNw[nodeId.toNat]! arena.cellSw[nodeId.toNat]! = p3 at h3 ⊢; rcases p3 with ⟨n10, a3⟩
      obtain ⟨hv3, hm3, _, _, _⟩ := h3
      have hm13 := hm12.trans hm3
      have hg4 := arenaValidGraph_centeredSubSubnodeOk (nodeId := nodeId) hv3 (fun _ => by rw [hm13.lvlEq hlt]; exact h5)
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredSubSubnode-Qn1smSk"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h4 := centeredSubSubnode_spec (id := nodeId) hv3 (fun _ => by rw [hm13.lvlEq hlt]; exact h5)
      generalize a3.centeredSubSubnode nodeId = p4 at h4 ⊢; rcases p4 with ⟨n11, a4⟩
      obtain ⟨hv4, _, _, _, _⟩ := h4
      flat_step_opaque
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      close_flat_leaf
  · have hge_t : arena.cellCount ≤ nodeId :=
      UInt32.le_iff_toNat_le.mpr (by have : ¬(nodeId.toNat < arena.cellCount.toNat) := hlt; omega)
    clear hv
    apply runJvmRes_map_of_runJvmResFast0 _ 500 _ _ _ rfl
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantNW_prog
    (conv => lhs; rw [ite_eq_left (by rw [compareUnsigned_sle']; exact decide_eq_true hge_t)])
    flat_norm_opaque
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantNW_prog
    simp only [Algorithm.FlatHashLifeArena.quadrantNW, hge_t, ↓reduceIte]

set_option maxHeartbeats 1200000 in
theorem flatHashLifeArena_quadrantNE_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId : UInt32)
    (hv : arenaValidGraph arena = true) :
    (runJvmRes 500 f_Algorithm_FlatHashLifeArena_quadrantNE_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (arena.quadrantNE nodeId).1, [(arena.quadrantNE nodeId).2]) := by
  by_cases hlt : nodeId < arena.cellCount
  · have hge_f : ¬(arena.cellCount ≤ nodeId) := by
      intro hge; have : nodeId.toNat < arena.cellCount.toNat := hlt
      have : arena.cellCount.toNat ≤ nodeId.toNat := hge; omega
    have ⟨h31, hnw, hne, hsw, hse, hlv⟩ := cellIdx_of_valid_mono hv (ArenaCellMono.refl arena) hlt
    have ⟨_, hkids5, hkidsgt⟩ := arenaValidGraph_node_kids hv hlt
    by_cases h5 : arena.cellLevel[nodeId.toNat]! = 5
    · obtain ⟨k1, k2, k3, k4, _⟩ := hkids5 h5
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k1
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k2
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k3
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k4
      clear hkids5 hkidsgt
      apply runJvmRes_map_of_runJvmResFast0 _ 500 _ _ _ rfl
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantNE_prog
      (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge_f]; exact Bool.false_ne_true)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantNE_prog
      (conv => lhs; rw [ite_eq_left (by dsimp only [getArenaU8]; rw [u8_sext_beq_five, h5]; decide)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantNE_prog
      try (repeat rw [centeredSubnodeLevel4_jvm_fold])
      simp only [Algorithm.FlatHashLifeArena.quadrantNE, hge_f, h5, beq_self_eq_true, ↓reduceIte]
      close_flat_leaf
    · obtain ⟨k1, k2, k3, k4, l1, l2, l3, l4, _⟩ := hkidsgt h5
      have h5b : (arena.cellLevel[nodeId.toNat]! == 5) = false := beq_false_of_ne h5
      apply runJvmRes_map_of_runJvmResFast0 _ 500 _ _ _ rfl
      (conv => rhs; simp only [Algorithm.FlatHashLifeArena.quadrantNE, hge_f, ↓reduceIte, h5b, Bool.false_eq_true])
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantNE_prog
      (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge_f]; exact Bool.false_ne_true)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantNE_prog
      (conv => lhs; rw [ite_eq_right (by dsimp only [getArenaU8]; rw [u8_sext_beq_five, h5b]; decide)])
      flat_norm_opaque
      have hg1 := arenaValidGraph_centeredHorizOk (wId := arena.cellNw[nodeId.toNat]!) (eId := arena.cellNe[nodeId.toNat]!) hv
        (fun _ _ => by rw [l1, l2])
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredHorizontal-BltQuoY"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h1 := centeredHorizontal_spec (wId := arena.cellNw[nodeId.toNat]!) (eId := arena.cellNe[nodeId.toNat]!) hv
        (fun _ _ => by rw [l1, l2])
      generalize arena.centeredHorizontal arena.cellNw[nodeId.toNat]! arena.cellNe[nodeId.toNat]! = p1 at h1 ⊢; rcases p1 with ⟨n01, a1⟩
      obtain ⟨hv1, hm1, _, _, _⟩ := h1
      have hg2 := arenaValidGraph_centeredSubnodeOk (nodeId := arena.cellNe[nodeId.toNat]!) hv1
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredSubnode-Qn1smSk"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h2 := centeredSubnode_spec (id := arena.cellNe[nodeId.toNat]!) hv1
      generalize a1.centeredSubnode arena.cellNe[nodeId.toNat]! = p2 at h2 ⊢; rcases p2 with ⟨n02, a2⟩
      obtain ⟨hv2, hm2, _, _, _⟩ := h2
      have hm12 := hm1.trans hm2
      have hg3 := arenaValidGraph_centeredSubSubnodeOk (nodeId := nodeId) hv2 (fun _ => by rw [hm12.lvlEq hlt]; exact h5)
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredSubSubnode-Qn1smSk"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h3 := centeredSubSubnode_spec (id := nodeId) hv2 (fun _ => by rw [hm12.lvlEq hlt]; exact h5)
      generalize a2.centeredSubSubnode nodeId = p3 at h3 ⊢; rcases p3 with ⟨n11, a3⟩
      obtain ⟨hv3, hm3, _, _, _⟩ := h3
      have hm13 := hm12.trans hm3
      have hg4 := arenaValidGraph_centeredVertOk (nId := arena.cellNe[nodeId.toNat]!) (sId := arena.cellSe[nodeId.toNat]!) hv3
        (fun _ _ => by rw [hm13.lvlEq k2, hm13.lvlEq k4, l2, l4])
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredVertical-BltQuoY"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h4 := centeredVertical_spec (nId := arena.cellNe[nodeId.toNat]!) (sId := arena.cellSe[nodeId.toNat]!) hv3
        (fun _ _ => by rw [hm13.lvlEq k2, hm13.lvlEq k4, l2, l4])
      generalize a3.centeredVertical arena.cellNe[nodeId.toNat]! arena.cellSe[nodeId.toNat]! = p4 at h4 ⊢; rcases p4 with ⟨n12, a4⟩
      obtain ⟨hv4, _, _, _, _⟩ := h4
      flat_step_opaque
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      close_flat_leaf
  · have hge_t : arena.cellCount ≤ nodeId :=
      UInt32.le_iff_toNat_le.mpr (by have : ¬(nodeId.toNat < arena.cellCount.toNat) := hlt; omega)
    clear hv
    apply runJvmRes_map_of_runJvmResFast0 _ 500 _ _ _ rfl
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantNE_prog
    (conv => lhs; rw [ite_eq_left (by rw [compareUnsigned_sle']; exact decide_eq_true hge_t)])
    flat_norm_opaque
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantNE_prog
    simp only [Algorithm.FlatHashLifeArena.quadrantNE, hge_t, ↓reduceIte]

set_option maxHeartbeats 1200000 in
theorem flatHashLifeArena_quadrantSW_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId : UInt32)
    (hv : arenaValidGraph arena = true) :
    (runJvmRes 500 f_Algorithm_FlatHashLifeArena_quadrantSW_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (arena.quadrantSW nodeId).1, [(arena.quadrantSW nodeId).2]) := by
  by_cases hlt : nodeId < arena.cellCount
  · have hge_f : ¬(arena.cellCount ≤ nodeId) := by
      intro hge; have : nodeId.toNat < arena.cellCount.toNat := hlt
      have : arena.cellCount.toNat ≤ nodeId.toNat := hge; omega
    have ⟨h31, hnw, hne, hsw, hse, hlv⟩ := cellIdx_of_valid_mono hv (ArenaCellMono.refl arena) hlt
    have ⟨_, hkids5, hkidsgt⟩ := arenaValidGraph_node_kids hv hlt
    by_cases h5 : arena.cellLevel[nodeId.toNat]! = 5
    · obtain ⟨k1, k2, k3, k4, _⟩ := hkids5 h5
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k1
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k2
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k3
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k4
      clear hkids5 hkidsgt
      apply runJvmRes_map_of_runJvmResFast0 _ 500 _ _ _ rfl
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantSW_prog
      (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge_f]; exact Bool.false_ne_true)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantSW_prog
      (conv => lhs; rw [ite_eq_left (by dsimp only [getArenaU8]; rw [u8_sext_beq_five, h5]; decide)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantSW_prog
      try (repeat rw [centeredSubnodeLevel4_jvm_fold])
      simp only [Algorithm.FlatHashLifeArena.quadrantSW, hge_f, h5, beq_self_eq_true, ↓reduceIte]
      close_flat_leaf
    · obtain ⟨k1, k2, k3, k4, l1, l2, l3, l4, _⟩ := hkidsgt h5
      have h5b : (arena.cellLevel[nodeId.toNat]! == 5) = false := beq_false_of_ne h5
      apply runJvmRes_map_of_runJvmResFast0 _ 500 _ _ _ rfl
      (conv => rhs; simp only [Algorithm.FlatHashLifeArena.quadrantSW, hge_f, ↓reduceIte, h5b, Bool.false_eq_true])
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantSW_prog
      (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge_f]; exact Bool.false_ne_true)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantSW_prog
      (conv => lhs; rw [ite_eq_right (by dsimp only [getArenaU8]; rw [u8_sext_beq_five, h5b]; decide)])
      flat_norm_opaque
      have hg1 := arenaValidGraph_centeredVertOk (nId := arena.cellNw[nodeId.toNat]!) (sId := arena.cellSw[nodeId.toNat]!) hv
        (fun _ _ => by rw [l1, l3])
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredVertical-BltQuoY"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h1 := centeredVertical_spec (nId := arena.cellNw[nodeId.toNat]!) (sId := arena.cellSw[nodeId.toNat]!) hv
        (fun _ _ => by rw [l1, l3])
      generalize arena.centeredVertical arena.cellNw[nodeId.toNat]! arena.cellSw[nodeId.toNat]! = p1 at h1 ⊢; rcases p1 with ⟨n10, a1⟩
      obtain ⟨hv1, hm1, _, _, _⟩ := h1
      have hg2 := arenaValidGraph_centeredSubSubnodeOk (nodeId := nodeId) hv1 (fun _ => by rw [hm1.lvlEq hlt]; exact h5)
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredSubSubnode-Qn1smSk"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h2 := centeredSubSubnode_spec (id := nodeId) hv1 (fun _ => by rw [hm1.lvlEq hlt]; exact h5)
      generalize a1.centeredSubSubnode nodeId = p2 at h2 ⊢; rcases p2 with ⟨n11, a2⟩
      obtain ⟨hv2, hm2, _, _, _⟩ := h2
      have hm12 := hm1.trans hm2
      have hg3 := arenaValidGraph_centeredSubnodeOk (nodeId := arena.cellSw[nodeId.toNat]!) hv2
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredSubnode-Qn1smSk"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h3 := centeredSubnode_spec (id := arena.cellSw[nodeId.toNat]!) hv2
      generalize a2.centeredSubnode arena.cellSw[nodeId.toNat]! = p3 at h3 ⊢; rcases p3 with ⟨n20, a3⟩
      obtain ⟨hv3, hm3, _, _, _⟩ := h3
      have hm13 := hm12.trans hm3
      have hg4 := arenaValidGraph_centeredHorizOk (wId := arena.cellSw[nodeId.toNat]!) (eId := arena.cellSe[nodeId.toNat]!) hv3
        (fun _ _ => by rw [hm13.lvlEq k3, hm13.lvlEq k4, l3, l4])
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredHorizontal-BltQuoY"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h4 := centeredHorizontal_spec (wId := arena.cellSw[nodeId.toNat]!) (eId := arena.cellSe[nodeId.toNat]!) hv3
        (fun _ _ => by rw [hm13.lvlEq k3, hm13.lvlEq k4, l3, l4])
      generalize a3.centeredHorizontal arena.cellSw[nodeId.toNat]! arena.cellSe[nodeId.toNat]! = p4 at h4 ⊢; rcases p4 with ⟨n21, a4⟩
      obtain ⟨hv4, _, _, _, _⟩ := h4
      flat_step_opaque
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      close_flat_leaf
  · have hge_t : arena.cellCount ≤ nodeId :=
      UInt32.le_iff_toNat_le.mpr (by have : ¬(nodeId.toNat < arena.cellCount.toNat) := hlt; omega)
    clear hv
    apply runJvmRes_map_of_runJvmResFast0 _ 500 _ _ _ rfl
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantSW_prog
    (conv => lhs; rw [ite_eq_left (by rw [compareUnsigned_sle']; exact decide_eq_true hge_t)])
    flat_norm_opaque
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantSW_prog
    simp only [Algorithm.FlatHashLifeArena.quadrantSW, hge_t, ↓reduceIte]

set_option maxHeartbeats 1200000 in
theorem flatHashLifeArena_quadrantSE_equiv (arena : Algorithm.FlatHashLifeArena) (nodeId : UInt32)
    (hv : arenaValidGraph arena = true) :
    (runJvmRes 500 f_Algorithm_FlatHashLifeArena_quadrantSE_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 nodeId)] [arena])).map
        (fun p => (p.1, p.2.heap.arenas)) =
      some (.i32 (arena.quadrantSE nodeId).1, [(arena.quadrantSE nodeId).2]) := by
  by_cases hlt : nodeId < arena.cellCount
  · have hge_f : ¬(arena.cellCount ≤ nodeId) := by
      intro hge; have : nodeId.toNat < arena.cellCount.toNat := hlt
      have : arena.cellCount.toNat ≤ nodeId.toNat := hge; omega
    have ⟨h31, hnw, hne, hsw, hse, hlv⟩ := cellIdx_of_valid_mono hv (ArenaCellMono.refl arena) hlt
    have ⟨_, hkids5, hkidsgt⟩ := arenaValidGraph_node_kids hv hlt
    by_cases h5 : arena.cellLevel[nodeId.toNat]! = 5
    · obtain ⟨k1, k2, k3, k4, _⟩ := hkids5 h5
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k1
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k2
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k3
      have ⟨_, _, _, _, _, _, _⟩ := l4IdxBounds_of_valid hv k4
      clear hkids5 hkidsgt
      apply runJvmRes_map_of_runJvmResFast0 _ 500 _ _ _ rfl
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantSE_prog
      (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge_f]; exact Bool.false_ne_true)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantSE_prog
      (conv => lhs; rw [ite_eq_left (by dsimp only [getArenaU8]; rw [u8_sext_beq_five, h5]; decide)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantSE_prog
      try (repeat rw [centeredSubnodeLevel4_jvm_fold])
      simp only [Algorithm.FlatHashLifeArena.quadrantSE, hge_f, h5, beq_self_eq_true, ↓reduceIte]
      close_flat_leaf
    · obtain ⟨k1, k2, k3, k4, l1, l2, l3, l4, _⟩ := hkidsgt h5
      have h5b : (arena.cellLevel[nodeId.toNat]! == 5) = false := beq_false_of_ne h5
      apply runJvmRes_map_of_runJvmResFast0 _ 500 _ _ _ rfl
      (conv => rhs; simp only [Algorithm.FlatHashLifeArena.quadrantSE, hge_f, ↓reduceIte, h5b, Bool.false_eq_true])
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantSE_prog
      (conv => lhs; rw [ite_eq_right (by rw [compareUnsigned_sle', decide_eq_false hge_f]; exact Bool.false_ne_true)])
      flat_norm_opaque
      flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantSE_prog
      (conv => lhs; rw [ite_eq_right (by dsimp only [getArenaU8]; rw [u8_sext_beq_five, h5b]; decide)])
      flat_norm_opaque
      have hg1 := arenaValidGraph_centeredSubSubnodeOk (nodeId := nodeId) hv (fun _ => h5)
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredSubSubnode-Qn1smSk"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h1 := centeredSubSubnode_spec (id := nodeId) hv (fun _ => h5)
      generalize arena.centeredSubSubnode nodeId = p1 at h1 ⊢; rcases p1 with ⟨n11, a1⟩
      obtain ⟨hv1, hm1, _, _, _⟩ := h1
      have hg2 := arenaValidGraph_centeredVertOk (nId := arena.cellNe[nodeId.toNat]!) (sId := arena.cellSe[nodeId.toNat]!) hv1
        (fun _ _ => by rw [hm1.lvlEq k2, hm1.lvlEq k4, l2, l4])
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredVertical-BltQuoY"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h2 := centeredVertical_spec (nId := arena.cellNe[nodeId.toNat]!) (sId := arena.cellSe[nodeId.toNat]!) hv1
        (fun _ _ => by rw [hm1.lvlEq k2, hm1.lvlEq k4, l2, l4])
      generalize a1.centeredVertical arena.cellNe[nodeId.toNat]! arena.cellSe[nodeId.toNat]! = p2 at h2 ⊢; rcases p2 with ⟨n12, a2⟩
      obtain ⟨hv2, hm2, _, _, _⟩ := h2
      have hm12 := hm1.trans hm2
      have hg3 := arenaValidGraph_centeredHorizOk (wId := arena.cellSw[nodeId.toNat]!) (eId := arena.cellSe[nodeId.toNat]!) hv2
        (fun _ _ => by rw [hm12.lvlEq k3, hm12.lvlEq k4, l3, l4])
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredHorizontal-BltQuoY"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h3 := centeredHorizontal_spec (wId := arena.cellSw[nodeId.toNat]!) (eId := arena.cellSe[nodeId.toNat]!) hv2
        (fun _ _ => by rw [hm12.lvlEq k3, hm12.lvlEq k4, l3, l4])
      generalize a2.centeredHorizontal arena.cellSw[nodeId.toNat]! arena.cellSe[nodeId.toNat]! = p3 at h3 ⊢; rcases p3 with ⟨n21, a3⟩
      obtain ⟨hv3, hm3, _, _, _⟩ := h3
      have hg4 := arenaValidGraph_centeredSubnodeOk (nodeId := arena.cellSe[nodeId.toNat]!) hv3
      flat_step_through "f_Algorithm_FlatHashLifeArena_centeredSubnode-Qn1smSk"
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      have h4 := centeredSubnode_spec (id := arena.cellSe[nodeId.toNat]!) hv3
      generalize a3.centeredSubnode arena.cellSe[nodeId.toNat]! = p4 at h4 ⊢; rcases p4 with ⟨n22, a4⟩
      obtain ⟨hv4, _, _, _, _⟩ := h4
      flat_step_opaque
      (conv => lhs; dsimp only [getArenaU32, getArenaU64, getArenaU8])
      close_flat_leaf
  · have hge_t : arena.cellCount ≤ nodeId :=
      UInt32.le_iff_toNat_le.mpr (by have : ¬(nodeId.toNat < arena.cellCount.toNat) := hlt; omega)
    clear hv
    apply runJvmRes_map_of_runJvmResFast0 _ 500 _ _ _ rfl
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantSE_prog
    (conv => lhs; rw [ite_eq_left (by rw [compareUnsigned_sle']; exact decide_eq_true hge_t)])
    flat_norm_opaque
    flat_step_blk_opaque f_Algorithm_FlatHashLifeArena_quadrantSE_prog
    simp only [Algorithm.FlatHashLifeArena.quadrantSE, hge_t, ↓reduceIte]

end Algorithm.JvmVerification

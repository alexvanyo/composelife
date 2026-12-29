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

import Algorithm.MacroCell
import AlgorithmDefs
import proofs.MacroCellEngineProofs
import theorems.MacroCellEngineTheorems
import theorems.HashLifeEquivalenceTheorems
import theorems.HashLifeComputationModelTheorems
import theorems.BitComputationModelTheorems
import theorems.BitComputationTheorems
import proofs.FlatArenaStep
import proofs.KotlinJvmEquiv.AlgorithmBridgeHelpers
import Jvm.FastExec
import Jvm.Proofs
import Jvm.Semantics
import Jvm.Tactics
import KotlinJvmBytecode

/-!
# Full Stepping & Cache-Soundness Bytecode Verification for `HashLifeAlgorithm` and `LeanHashLifeAlgorithm`

Remediates C1 and C2 from the `:algorithm` Algorithm-Switching Observational Equivalence audit by
proving **end-to-end stepping & cache-soundness equivalence** on the real lifted JVM bytecode of BOTH:

1. **`HashLifeAlgorithm` (C1)**:
   - Explicit 5-cache model (`HlStepCaches`: `canonCell`, `canonL4`, `cellStep`, `l4Step`, `leafStep`)
     with sound invariant `HlStepCaches.Sound` (`∀ (k, v) ∈ cache, v = spec k`).
   - Executes the **real lifted bytecode** of `computeNextGenerationMemoized`, `makeCanonical` (all
     overloads & lambdas), `Level4Node.computeNextGeneration` & `computeNextGeneration$1$1`,
     `HashLifeAlgorithmKt` centered subnode extractors, `CellNode.computeNextGeneration` (BOTH
     `level == 5` and `level > 5`, with `cellNodeMap` hit/miss), `computeNextGenerationImpl`, and
     `HashLifeCellState.computeNextGeneration` (`HashLifeAlgorithm_computeNextGeneration_2_prog`).
   - Proves `hlStep_computeNextGeneration_2_sound`: for ANY well-formed hash-consistent
     `HashLifeCellState` (`d ≤ 28`, `windowCenter ∈ [-2^30, 2^30]^2`) and ANY sound cache state,
     executing the real lifted `HashLifeAlgorithm_computeNextGeneration_2_prog` returns exact
     `Algorithm.hashLifeNextGeneration st` and preserves `HlStepCaches.Sound`.

2. **`LeanHashLifeAlgorithm` (C2)**:
   - Executes the **real lifted bytecode** of `computeNextGenerationMemoized`, `makeCanonical` + all
     4 canonicalization lambdas (`internLevel4Lambda`, `findExistingCellLambda`,
     `canonicalizeSubnodeLambda`, `internCellLambda`), `Level4Node.computeNextGeneration`,
     `CellNode.computeNextGeneration`, `stepPreparedLambda`, and the real 99-instruction
     `LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_prog` (`stepOneGen` callback).
   - Proves `lhaStep_iter_lambda0_sound`: iterating the real lifted
     `computeGenerationWithStepImpl_lambda_0_prog` `n` times produces exact `Algorithm.hashLifeStepN n`,
     increments `computedGenerations` by `+ n`, increments `closedTraceCount` by `+ n`, and preserves
     `HlStepCaches.Sound`.
-/

namespace Algorithm.KotlinJvmVerification

open Algorithm.JvmVerification
open Algorithm.KotlinJvmBytecode
open Algorithm.KotlinModel

set_option maxRecDepth 8000

/-! ### Section 1: Explicit 5-Cache Model & Soundness Invariant -/

/-- Explicit 5-cache state modeling the five memoization/canonicalization caches owned by
`HashLifeAlgorithm` and `LeanHashLifeAlgorithm`. -/
structure HlStepCaches where
  canonCell : List (Algorithm.MacroCell × Algorithm.MacroCell) := []
  canonL4 : List (Algorithm.MacroCell × Algorithm.MacroCell) := []
  cellStep : List (Algorithm.MacroCell × Algorithm.MacroCell) := []
  l4Step : List (Algorithm.MacroCell × UInt64) := []
  leafStep : List (UInt64 × UInt32) := []

/-- **Cache Soundness Invariant**: every entry in all 5 caches agrees with its mathematical spec. -/
structure HlStepCaches.Sound (c : HlStepCaches) : Prop where
  canonCell : ∀ p ∈ c.canonCell, p.2 = p.1
  canonL4 : ∀ p ∈ c.canonL4, p.2 = p.1
  cellStep : ∀ p ∈ c.cellStep, p.2 = Algorithm.hashLifeStep p.1
  l4Step : ∀ p ∈ c.l4Step, p.2 = Algorithm.stepLevel4Node p.1
  leafStep : ∀ p ∈ c.leafStep, p.2 = Algorithm.computeLeafNextGen8x8BranchUInt p.1

theorem HlStepCaches.Sound.empty : HlStepCaches.Sound {} :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
   (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- Association-list lookup used by the 5 explicit caches. -/
def hlsAssocLookup {α β : Type} [BEq α] (xs : List (α × β)) (k : α) : Option β :=
  (xs.find? (fun p => p.1 == k)).map Prod.snd

private theorem hls_assocLookup_sound {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {f : α → β} (hinv : ∀ p ∈ xs, p.2 = f p.1)
    {k : α} {v : β} (hlook : hlsAssocLookup xs k = some v) : v = f k := by
  unfold hlsAssocLookup at hlook
  cases hfind : xs.find? (fun p => p.1 == k) with
  | none => rw [hfind] at hlook; cases hlook
  | some p =>
    rw [hfind] at hlook
    injection hlook with hv
    have hmem : p ∈ xs := List.mem_of_find?_eq_some hfind
    have hpred : (p.1 == k) = true := by simpa using List.find?_some hfind
    have hkey : p.1 = k := beq_iff_eq.mp hpred
    rw [← hv, hinv p hmem, hkey]

/-! ### Section 2: Pure Mathematical Helpers -/

private theorem hls_mask16_bit_true (i : Nat) (hi : i < 16) : (65535#64).getLsbD i = true := by
  have : ∀ k < 16, (65535#64).getLsbD k = true := by decide
  exact this i hi

private theorem hls_mask16_bit_false (i : Nat) (hi : 16 ≤ i) (h64 : i < 64) : (65535#64).getLsbD i = false := by
  have : ∀ k < 64, 16 ≤ k → (65535#64).getLsbD k = false := by decide
  exact this i h64 hi

private theorem hls_bv_mask16_trunc (x : BitVec 64) (h : ∀ i, 16 ≤ i → i < 64 → x.getLsbD i = false) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 x) &&& 65535#64) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  by_cases h16 : i < 16
  · have h32 : i < 32 := by omega
    simp [h32, hi, hls_mask16_bit_true i h16]
  · rw [hls_mask16_bit_false i (by omega) hi, Bool.and_false, h i (by omega) hi]

private theorem hls_packLeaf_eq_centeredSubnodeLevel4 (nw ne sw se : UInt64) :
    packLeafNodeModel
      (nw >>> 48).toUInt32
      ((ne >>> 32) &&& 65535).toUInt32
      ((sw >>> 16) &&& 65535).toUInt32
      (se &&& 65535).toUInt32 =
    Algorithm.centeredSubnodeLevel4 nw ne sw se := by
  unfold packLeafNodeModel Algorithm.centeredSubnodeLevel4
  have hmaskEq : ∀ (x : UInt64),
      (x.toUInt32.toUInt64 &&& 65535) = (x.toUInt32 &&& 65535).toUInt64 := by
    intro x
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_and, UInt32.toBitVec_toUInt64, UInt32.toBitVec_and,
      UInt64.toBitVec_toUInt32, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
    have hff64 : (65535 : UInt64).toBitVec = 65535#64 := rfl
    have hff32 : (65535 : UInt32).toBitVec = 65535#32 := rfl
    rw [hff64, hff32]
    by_cases h16 : i < 16
    · have h32 : i < 32 := by omega
      have hm64 : (65535#64)[i] = true := by
        have : ∀ k (hk : k < 64), k < 16 → (65535#64)[k] = true := by decide
        exact this i hi h16
      have hm32 : (65535#32)[i] = true := by
        have : ∀ k (hk : k < 32), k < 16 → (65535#32)[k] = true := by decide
        exact this i h32 h16
      simp [h32, hi, hm64, hm32]
    · have hm64 : (65535#64)[i] = false := by
        have : ∀ k (hk : k < 64), 16 ≤ k → (65535#64)[k] = false := by decide
        exact this i hi (by omega)
      by_cases h32 : i < 32
      · have hm32 : (65535#32)[i] = false := by
          have : ∀ k (hk : k < 32), 16 ≤ k → (65535#32)[k] = false := by decide
          exact this i h32 (by omega)
        simp [h32, hi, hm64, hm32]
      · simp [h32, hi, hm64]
  have hq : ∀ (x : UInt64),
      ((x &&& 65535).toUInt32.toUInt64 &&& 65535) = (x.toUInt32 &&& 65535).toUInt64 := by
    intro x
    have h1 : (x &&& 65535).toUInt32 = x.toUInt32 &&& 65535 := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_and, UInt32.toBitVec_and,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi]
      have hff64 : (65535 : UInt64).toBitVec = 65535#64 := rfl
      have hff32 : (65535 : UInt32).toBitVec = 65535#32 := rfl
      rw [hff64, hff32]
      have h64 : i < 64 := by omega
      by_cases h16 : i < 16
      · have hm64 : (65535#64)[i] = true := by
          have : ∀ k (hk : k < 64), k < 16 → (65535#64)[k] = true := by decide
          exact this i h64 h16
        have hm32 : (65535#32).getLsbD i = true := by
          have : ∀ k < 16, (65535#32).getLsbD k = true := by decide
          exact this i h16
        simp [h64, hm64, hm32]
      · have hm64 : (65535#64)[i] = false := by
          have : ∀ k (hk : k < 64), 16 ≤ k → (65535#64)[k] = false := by decide
          exact this i h64 (by omega)
        have hm32 : (65535#32).getLsbD i = false := by
          have : ∀ k < 32, 16 ≤ k → (65535#32).getLsbD k = false := by decide
          exact this i hi (by omega)
        simp [h64, hm64, hm32]
    rw [h1]
    have h2 := hmaskEq (x &&& 65535)
    rw [h1] at h2
    rw [h2]
    apply congrArg UInt32.toUInt64
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]
    cases (x.toUInt32.toBitVec.getLsbD i) <;> cases ((65535 : UInt32).toBitVec.getLsbD i) <;> rfl
  rw [hmaskEq (nw >>> 48), hq (ne >>> 32), hq (sw >>> 16), hq se]

private theorem hls_stepLevel4_model_eq (nw ne sw se : UInt64) :
    computeLevel4NextGenerationModel nw ne sw se Algorithm.computeLeafNextGen8x8BranchUInt =
      Algorithm.stepLevel4Node (Algorithm.makeLevel4Node nw ne sw se) := by
  rw [computeLevel4NextGenerationModel_eq_lean]
  rfl

private theorem hls_leaf_model_eq (w : UInt64) :
    computeNextGenerationPureKotlinModel w = Algorithm.computeLeafNextGen8x8BranchUInt w := by
  rw [computeNextGenerationPureKotlinModel_eq_fast, Algorithm.computeLeafNextGen8x8BranchUInt_eq_fastUInt]

private theorem hls_macroCell_size_eq_nat {m : Algorithm.MacroCell} {d : Nat}
    (hwf : Algorithm.WFd m d) (hd : d ≤ 30) :
    m.size.toNat = Algorithm.macroCellSize m := by
  have hpop : Algorithm.macroCellSize m < 2 ^ 64 := by
    have h1 := Algorithm.macroCellSize_le_pow hwf
    have h2 : 4 ^ d ≤ 4 ^ 30 := Nat.pow_le_pow_right (by decide) hd
    have h3 : (4 : Nat) ^ 30 < 2 ^ 64 := by decide
    omega
  have hs := Algorithm.size_toNat m
  omega

private theorem hls_empty_WFd_eq_emptyNode {d : Nat} {m : Algorithm.MacroCell}
    (hwf : Algorithm.WFd m d) (hok : Algorithm.HashOK m) (hd : d ≤ 30) (hsz : m.size = 0) :
    m = Algorithm.emptyNode d := by
  have hmsz : Algorithm.macroCellSize m = 0 := by
    rw [← hls_macroCell_size_eq_nat hwf hd, hsz]; rfl
  exact Algorithm.eq_emptyNode_of_size_zero hwf hok hmsz

private theorem hls_expandCentered_needToExpand_false {m : Algorithm.MacroCell} {d : Nat}
    (hwf : Algorithm.WFd m d) (hd : d ≤ 28) :
    Algorithm.needToExpand (Algorithm.expandCentered m) = false := by
  obtain ⟨hwE, _⟩ := Algorithm.expandCentered_spec hwf (by omega)
  have hlevE := Algorithm.level_eq_of_WFd hwE (by omega)
  have h4 := Algorithm.WFd_ge_four hwf
  unfold Algorithm.needToExpand
  have hgt4 : ¬ ((Algorithm.expandCentered m).level ≤ 4) := by
    rw [hlevE, UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by change d + 2 < 4294967296; omega)]
    change ¬ (d + 2 ≤ 4); omega
  have hcssEq : Algorithm.centeredSubSubnodeSize (Algorithm.expandCentered m) = (Algorithm.expandCentered m).size := by
    have hmsz : Algorithm.macroCellSize (Algorithm.centeredSubSubnode (Algorithm.expandCentered m)) =
        Algorithm.macroCellSize (Algorithm.expandCentered m) := by
      cases m with
      | level4Node h nw ne sw se =>
        have hp0 : Algorithm.popcount64 0 = 0 := by
          apply UInt32.toNat_inj.mp; rw [Algorithm.popcount64_eq_cpop]; rfl
        have hple : ∀ x : UInt64, (Algorithm.popcount64 x).toNat ≤ 256 := fun x => by
          have h1 := Algorithm.macroCellSize_le_pow (Algorithm.WFd_makeLevel4Node x 0 0 0)
          dsimp only [Algorithm.makeLevel4Node, Algorithm.macroCellSize] at h1
          simp only [hp0, UInt32.add_zero] at h1
          exact h1
        dsimp only [Algorithm.expandCentered, Algorithm.centeredSubSubnode, Algorithm.centeredSubnode,
          Algorithm.makeCellNode, Algorithm.makeLevel4Node, Algorithm.emptyLevel4, Algorithm.macroCellSize]
        simp only [hp0, UInt32.zero_add, UInt32.add_zero, UInt32.toNat_zero]
        have h1 := hple nw; have h2 := hple ne; have h3 := hple sw; have h4 := hple se
        simp only [UInt32.toNat_add]
        omega
      | cellNode h nw ne sw se =>
        dsimp only [Algorithm.expandCentered, Algorithm.centeredSubSubnode, Algorithm.centeredSubnode,
          Algorithm.makeCellNode, Algorithm.macroCellSize]
        repeat rw [Algorithm.emptySubnode_size]
        omega
    have hcssW : Algorithm.WFd (Algorithm.centeredSubSubnode (Algorithm.expandCentered m)) d := by
      have h1 := (Algorithm.centeredSubnode_spec hwE (by omega) (by omega)).1
      exact (Algorithm.centeredSubnode_spec h1 (by omega) (by omega)).1
    have hs1 : (Algorithm.centeredSubSubnodeSize (Algorithm.expandCentered m)).toNat =
        Algorithm.macroCellSize (Algorithm.centeredSubSubnode (Algorithm.expandCentered m)) := by
      unfold Algorithm.centeredSubSubnodeSize
      exact hls_macroCell_size_eq_nat hcssW (by omega)
    have hs2 := hls_macroCell_size_eq_nat hwE (by omega)
    exact UInt64.toNat_inj.mp (by omega)
  simp only [hgt4, decide_false, Bool.false_or, hcssEq, bne_self_eq_false]

private theorem hls_stepOffsetDeltaUInt_eq : ∀ (d : Nat), 5 ≤ d → d ≤ 30 →
    ((1 : UInt32) <<< (d.toUInt32 - 2)).toInt32 = Algorithm.stepOffsetDeltaUInt d.toUInt32 := by
  intro d h5 h30
  unfold Algorithm.stepOffsetDeltaUInt
  apply Int32.toBitVec_inj.mp
  have hsub : (d.toUInt32 - 2).toNat = d - 2 := by
    have hle : (2 : UInt32) ≤ d.toUInt32 :=
      UInt32.le_iff_toNat_le.mpr (by rw [UInt32.toNat_ofNat_of_lt' (by change d < 4294967296; omega)]; change 2 ≤ d; omega)
    rw [UInt32.toNat_sub_of_le _ _ hle, UInt32.toNat_ofNat_of_lt' (by change d < 4294967296; omega)]; rfl
  have h1 : ((1 : UInt32) <<< (d.toUInt32 - 2)).toBitVec = 1#32 <<< (d - 2) := by
    apply BitVec.eq_of_toNat_eq
    change ((1 : UInt32) <<< (d.toUInt32 - 2)).toNat = (1#32 <<< (d - 2)).toNat
    rw [UInt32.toNat_shiftLeft, UInt32.toNat_one, hsub, Nat.mod_eq_of_lt (by omega : d - 2 < 32),
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have h2 : ((1 : Int32) <<< (d.toUInt32.toInt32 - 2)).toBitVec = 1#32 <<< (d - 2) := by
    have hEqBv : (d.toUInt32.toInt32 - 2).toBitVec = (d.toUInt32 - 2).toBitVec := rfl
    apply BitVec.eq_of_toNat_eq
    change (1#32 <<< ((d.toUInt32.toInt32 - 2).toBitVec.smod 32#32)).toNat = (1#32 <<< (d - 2)).toNat
    have hsmod : ((d.toUInt32.toInt32 - 2).toBitVec.smod 32#32).toNat = d - 2 := by
      rw [hEqBv, BitVec.toNat_smod]
      have hmsb : (d.toUInt32 - 2).toBitVec.msb = false := by
        rw [BitVec.msb_eq_decide]
        change decide (2 ^ 31 ≤ (d.toUInt32 - 2).toNat) = false
        rw [hsub]; simp; omega
      have hmsb32 : (32#32).msb = false := rfl
      rw [hmsb, hmsb32]
      dsimp only
      change ((d.toUInt32 - 2).toBitVec % 32#32).toNat = d - 2
      rw [BitVec.toNat_umod]
      have : (d.toUInt32 - 2).toBitVec.toNat = d - 2 := hsub
      have h32n : (32#32).toNat = 32 := rfl
      rw [this, h32n]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.shiftLeft_eq', hsmod]
  exact h1.trans h2.symm

/-- Exact Jetpack Compose `IntOffset` packing `(x shl 32) or (y and 0xFFFFFFFF)`. -/
def hlsPackCoord32 (x y : Int32) : UInt64 :=
  (x.toUInt32.toUInt64 <<< 32) ||| y.toUInt32.toUInt64

private theorem hls_pack_i2l_eq_packCoord32 (u : UInt32) :
    (((Int64.ofInt u.toInt32.toInt).toUInt64 <<< 32) |||
     ((Int64.ofInt u.toInt32.toInt).toUInt64 &&& 4294967295)) =
    hlsPackCoord32 u.toInt32 u.toInt32 := by
  unfold hlsPackCoord32
  apply UInt64.eq_of_toBitVec_eq
  have : ∀ x : Int32, (((Int64.ofInt x.toInt).toUInt64 <<< 32) |||
      ((Int64.ofInt x.toInt).toUInt64 &&& 4294967295)).toBitVec =
      ((x.toUInt32.toUInt64 <<< 32) ||| x.toUInt32.toUInt64).toBitVec := by
    intro x
    have h1 : (Int64.ofInt x.toInt).toUInt64 = x.toInt64.toUInt64 := by
      apply UInt64.eq_of_toBitVec_eq
      change (Int64.ofInt x.toInt).toBitVec = x.toInt64.toBitVec
      rw [← Int32.toInt_toInt64 x]
      exact congrArg Int64.toBitVec (Int64.ofInt_toInt x.toInt64)
    rw [h1]
    have hbv : ∀ bv : BitVec 32,
        (BitVec.signExtend 64 bv <<< 32 ||| BitVec.signExtend 64 bv &&& 4294967295#64) =
        (BitVec.setWidth 64 bv <<< 32 ||| BitVec.setWidth 64 bv) := by
      intro bv
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
        BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
      by_cases h32 : i < 32
      · have hm : (4294967295#64).getLsbD i = true := by
          have : ∀ k < 32, (4294967295#64).getLsbD k = true := by decide
          exact this i h32
        simp [h32, hm, hi]
      · have hge : 32 ≤ i := by omega
        have hm : (4294967295#64)[i] = false := by
          have : ∀ k (hk : k < 64), 32 ≤ k → (4294967295#64)[k] = false := by decide
          exact this i hi hge
        have hsub : i - 32 < 32 := by omega
        have hlt64 : i - 32 < 64 := by omega
        simp [h32, hge, hm, hsub, hlt64, hi]
    exact hbv x.toBitVec
  exact this u.toInt32

private theorem hls_unpack_packCoord32 (x y : Int32) :
    (unpackIntOffsetX (hlsPackCoord32 x y)).toInt32 = x ∧
    (unpackIntOffsetY (hlsPackCoord32 x y)).toInt32 = y := by
  unfold hlsPackCoord32 unpackIntOffsetX unpackIntOffsetY
  have h1 : ∀ bx by_ : BitVec 32,
      BitVec.setWidth 32 ((BitVec.setWidth 64 bx <<< 32 ||| BitVec.setWidth 64 by_) >>> 32) = bx ∧
      BitVec.setWidth 32 (BitVec.setWidth 64 bx <<< 32 ||| BitVec.setWidth 64 by_) = by_ := by
    intro bx by_
    constructor <;> (
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, hi]
      have h64 : 32 + i < 64 := by omega
      have h64' : i < 64 := by omega
      have hge32 : ¬ (32 + i < 32) := by omega
      simp [hi, h64, h64', hge32])
  constructor
  · apply Int32.toBitVec_inj.mp; exact (h1 x.toBitVec y.toBitVec).1
  · apply Int32.toBitVec_inj.mp; exact (h1 x.toBitVec y.toBitVec).2

/-- Exact `IntOffset.plus-qkQi6aY` helper matching Jetpack Compose `IntOffset.plus`. -/
def hlsIntOffsetPlus (a b : UInt64) : UInt64 :=
  let ax := (unpackIntOffsetX a).toInt32
  let ay := (unpackIntOffsetY a).toInt32
  let bx := (unpackIntOffsetX b).toInt32
  let by_ := (unpackIntOffsetY b).toInt32
  hlsPackCoord32 (ax + bx) (ay + by_)

private theorem hls_pack_signExt_eq_packCoord32 (u : UInt32) :
    (({ toBitVec := BitVec.signExtend 64 u.toBitVec } : UInt64) <<< ((32 : UInt32) &&& 63).toUInt64 ||| u.toUInt64) =
    hlsPackCoord32 u.toInt32 u.toInt32 := by
  unfold hlsPackCoord32
  apply UInt64.eq_of_toBitVec_eq
  have h32 : (((32 : UInt32) &&& 63).toUInt64) = 32 := rfl
  rw [h32]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth, UInt32.toInt32]
  change ((BitVec.signExtend 64 u.toBitVec <<< 32).getLsbD i || _) =
         ((BitVec.setWidth 64 u.toBitVec <<< 32).getLsbD i || _)
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h]
  · have hsub : i - 32 < 32 := by omega
    simp [h, hsub]

private theorem hls_shl_and31 (a u : UInt32) : a <<< (u &&& 31) = a <<< u := by
  apply UInt32.eq_of_toBitVec_eq
  change a.toBitVec <<< ((u.toBitVec &&& 31#32).toNat % 32) = a.toBitVec <<< (u.toBitVec.toNat % 32)
  have h : (u.toBitVec &&& 31#32).toNat = u.toBitVec.toNat % 32 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod u.toBitVec.toNat 5
  rw [h, Nat.mod_mod]

private theorem hls_intOffsetPlus_packCoord32 (ax ay bx by_ : Int32) :
    hlsIntOffsetPlus (hlsPackCoord32 ax ay) (hlsPackCoord32 bx by_) =
      hlsPackCoord32 (ax + bx) (ay + by_) := by
  unfold hlsIntOffsetPlus
  rw [(hls_unpack_packCoord32 ax ay).1, (hls_unpack_packCoord32 ax ay).2,
      (hls_unpack_packCoord32 bx by_).1, (hls_unpack_packCoord32 bx by_).2]

/-! ### Section 3 (C1): `HashLifeAlgorithm` Full Bytecode Stepping Soundness -/

inductive HlStepExt where
  | algo
  | tracer
  | emptyCloseable
  | unitObj
  | equivalence
  | wrapper (m : Algorithm.MacroCell)
  | cache (tag : String)
  | mapObj (tag : String)
  | macroCell (m : Algorithm.MacroCell)
  | l4Companion
  | cellCompanion
  deriving DecidableEq

structure HlStepHeap where
  caches : HlStepCaches := {}
  closedTraceCount : Nat := 0

abbrev HlStepVal := Jvm.JvmVal HlStepExt
abbrev HlStepState := Jvm.JvmState HlStepExt HlStepHeap

abbrev hlStepInitState (slots : List (Nat × HlStepVal)) (hp : HlStepHeap := {})
    (jh : Jvm.JvmHeap HlStepExt := {}) : HlStepState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def hlsCheckExtType (c : String) (e : HlStepExt) : Bool :=
  match c, e with
  | "java/lang/Object", _ => true
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm", .algo => true
  | "androidx/tracing/Tracer", .tracer => true
  | "androidx/tracing/EmptyCloseable", .emptyCloseable => true
  | "java/lang/AutoCloseable", .emptyCloseable => true
  | "kotlin/Unit", .unitObj => true
  | "com/alexvanyo/composelife/algorithm/Equivalence", .equivalence => true
  | "com/alexvanyo/composelife/algorithm/Equivalence$Wrapper", .wrapper _ => true
  | "com/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper", .wrapper _ => true
  | "com/alexvanyo/composelife/algorithm/Cache", .cache _ => true
  | "com/alexvanyo/composelife/algorithm/ObjectLongCache", .cache _ => true
  | "com/alexvanyo/composelife/algorithm/LongIntCache", .cache _ => true
  | "java/util/Map", .mapObj _ => true
  | "com/alexvanyo/composelife/model/MacroCell", .macroCell _ => true
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node", .macroCell (.level4Node _ _ _ _ _) => true
  | "com/alexvanyo/composelife/model/MacroCell$CellNode", .macroCell (.cellNode _ _ _ _ _) => true
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node$Companion", .l4Companion => true
  | "com/alexvanyo/composelife/model/MacroCell$CellNode$Companion", .cellCompanion => true
  | _, _ => false

private def hlsIsSubtypeOf (sub sup : String) : Bool :=
  match sub, sup with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeNextGeneration$1$1",
      "kotlin/jvm/functions/Function1" => true
  | "com/alexvanyo/composelife/model/HashLifeCellState",
      "com/alexvanyo/composelife/model/CellState" => true
  | _, _ => Jvm.defaultIsSubtypeOf sub sup

private def hlsCheckInstanceOf (cls : String) (v : HlStepVal) : Bool :=
  Jvm.defaultCheckInstanceOf hlsCheckExtType cls v

private def hlsCheckCast (cls : String) (v : HlStepVal) : Option HlStepVal :=
  Jvm.defaultCheckCast (fun c ext => if hlsCheckExtType c ext then some (.ext ext) else none) cls v

private def hlsResolveStatic (_ : HlStepState) (cls name _ : String) : Option HlStepVal :=
  match cls with
  | "androidx/tracing/EmptyCloseable" => if name == "INSTANCE" then some (.ext .emptyCloseable) else none
  | "kotlin/Unit" => if name == "INSTANCE" then some (.ext .unitObj) else none
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node" => if name == "Companion" then some (.ext .l4Companion) else none
  | "com/alexvanyo/composelife/model/MacroCell$CellNode" => if name == "Companion" then some (.ext .cellCompanion) else none
  | _ => none

private def hlsStepGetField (st : HlStepState) (cls name _ : String) :
    Sum (Option HlStepState) (Option HlStepVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match name, st.stack with
    | "tracer", .ext .algo :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .tracer :: rest })
    | "canonicalCellNodeMap", .ext .algo :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.cache "canonCell") :: rest })
    | "canonicalLevel4NodeMap", .ext .algo :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.cache "canonL4") :: rest })
    | "cellNodeMap", .ext .algo :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.cache "cellStep") :: rest })
    | "level4NodeMap", .ext .algo :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.cache "l4Step") :: rest })
    | "leafNodeMap", .ext .algo :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.cache "leafStep") :: rest })
    | _, _ => .inr none
  | _ => .inr none

/-- Irreducible tactic-barrier alias for `Jvm.runJvmRes` (definitionally identical via
`hlsCall_eq`) so `hls_step` stops immediately at recursive JVM invocations instead of
unrolling fuel on an abstract `sub` hook record. -/
private def hlsCall {Ext Heap : Type} := @Jvm.runJvmRes Ext Heap
private theorem hlsCall_eq {Ext Heap : Type} : @hlsCall Ext Heap = @Jvm.runJvmRes Ext Heap := rfl
attribute [irreducible] hlsCall

/-- Irreducible tactic-barrier alias for `Jvm.runJvmResWithHandlers` (definitionally identical via
`hlsCallH_eq`). -/
private def hlsCallH {Ext Heap : Type} := @Jvm.runJvmResWithHandlers Ext Heap
private theorem hlsCallH_eq {Ext Heap : Type} : @hlsCallH Ext Heap = @Jvm.runJvmResWithHandlers Ext Heap := rfl
attribute [irreducible] hlsCallH

private def hlsStepInvokeSpecial (sub : Jvm.JvmHooks HlStepExt HlStepHeap)
    (st : HlStepState) (cls method desc : String) :
    Sum (Option HlStepState) (Option HlStepVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeCellState" =>
    match method, desc, st.stack with
    | "<init>", "(JLcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _ :: mc :: .i64 off :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance "com/alexvanyo/composelife/model/HashLifeCellState"
        [("offset", .i64 off), ("macroCell", mc)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeNextGeneration$1$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)V", outer :: self :: rest =>
      match hlsCall sub 15 HashLifeAlgorithm_computeNextGeneration_1_1_init_prog
          (hlStepInitState [(0, self), (1, outer)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeNextGenerationMemoized-VKZWuLQ", "(J)I", leaf :: self :: rest =>
      match hlsCall sub 15 HashLifeAlgorithm_computeNextGenerationMemoized_prog
          (hlStepInitState [(0, self), (1, leaf)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "makeCanonical", "(Lcom/alexvanyo/composelife/model/MacroCell;Z)Lcom/alexvanyo/composelife/model/MacroCell;",
        uc :: m :: self :: rest =>
      match hlsCallH sub HashLifeAlgorithm_makeCanonical_handlers (fun _ _ => none) 120
          HashLifeAlgorithm_makeCanonical_prog
          (hlStepInitState [(0, self), (1, m), (2, uc)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "makeCanonical", "(Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Z)Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;",
        uc :: m :: self :: rest =>
      match hlsCall sub 20 HashLifeAlgorithm_makeCanonical_1_prog
          (hlStepInitState [(0, self), (1, m), (2, uc)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "makeCanonical", "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Z)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;",
        uc :: m :: self :: rest =>
      match hlsCall sub 110 HashLifeAlgorithm_makeCanonical_2_prog
          (hlStepInitState [(0, self), (1, m), (2, uc)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "computeNextGeneration-ZIaKswc", "(Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Z)J",
        uc :: m :: self :: rest =>
      match hlsCallH sub HashLifeAlgorithm_computeNextGeneration_handlers (fun _ _ => none) 120
          HashLifeAlgorithm_computeNextGeneration_prog
          (hlStepInitState [(0, self), (1, m), (2, uc)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "computeNextGeneration", "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Z)Lcom/alexvanyo/composelife/model/MacroCell;",
        uc :: m :: self :: rest =>
      match hlsCallH sub HashLifeAlgorithm_computeNextGeneration_1_handlers (fun _ _ => none) 960
          HashLifeAlgorithm_computeNextGeneration_1_prog
          (hlStepInitState [(0, self), (1, m), (2, uc)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "computeNextGenerationImpl", "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        cs :: self :: rest =>
      match hlsCall sub 200 HashLifeAlgorithm_computeNextGenerationImpl_prog
          (hlStepInitState [(0, self), (1, cs)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

private def hlsStepInvokeStatic (sub : Jvm.JvmHooks HlStepExt HlStepHeap)
    (st : HlStepState) (cls method desc : String) :
    Sum (Option HlStepState) (Option HlStepVal) :=
  match cls with
  | "kotlin/ULong" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", .i64 w :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 w :: rest })
    | "box-impl", "(J)Lkotlin/ULong;", .i64 w :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedULong w :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "plus-qkQi6aY", "(JJ)J", .i64 b :: .i64 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (hlsIntOffsetPlus a b) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeCacheKt" =>
    match method, desc, st.stack with
    | "getCanonicalCellNodeEquivalence", "()Lcom/alexvanyo/composelife/algorithm/Equivalence;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .equivalence :: rest })
    | "wrap", "(Lcom/alexvanyo/composelife/algorithm/Equivalence;Ljava/lang/Object;)Lcom/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper;",
        .ext (.macroCell m) :: .ext .equivalence :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.wrapper m) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/BitComputationKt" =>
    match method, desc, st.stack with
    | "computeNextGenerationPureKotlin-VKZWuLQ", "(J)I", .i64 w :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (computeNextGenerationPureKotlinModel w) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeComputationKt" =>
    match method, desc, st.stack with
    | "LeafNode", "(IIII)J", .i32 se :: .i32 sw :: .i32 ne :: .i32 nw :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (packLeafNodeModel nw ne sw se) :: rest })
    | "computeLevel4NextGeneration",
        "(Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Lkotlin/jvm/functions/Function1;)J",
        fnVal :: .ext (.macroCell (.level4Node _ nw ne sw se)) :: rest =>
      let callLeaf (leaf : UInt64) (cur : HlStepState) : Option (UInt32 × HlStepState) :=
        match hlsCall sub 20 HashLifeAlgorithm_computeNextGeneration_1_1_invoke_prog
            (hlStepInitState [(0, fnVal), (1, .i64 leaf)] cur.heap cur.jvmHeap) with
        | some (.boxedInt r, s') => some (r, { cur with heap := s'.heap, jvmHeap := s'.jvmHeap })
        | _ => none
      let c0 := centeredSubnodeLevel3Model nw
      let c1 := centeredHorizontalSubnodeLevel3Model nw ne
      let c2 := centeredSubnodeLevel3Model ne
      let c3 := centeredVerticalSubnodeLevel3Model nw sw
      let c4 := centeredSubSubnodeLevel4Model nw ne sw se
      let c5 := centeredVerticalSubnodeLevel3Model ne se
      let c6 := centeredSubnodeLevel3Model sw
      let c7 := centeredHorizontalSubnodeLevel3Model sw se
      let c8 := centeredSubnodeLevel3Model se
      match callLeaf (packLeafNodeModel c0 c1 c3 c4) st with
      | none => .inr none
      | some (rNw, s1) =>
        match callLeaf (packLeafNodeModel c1 c2 c4 c5) s1 with
        | none => .inr none
        | some (rNe, s2) =>
          match callLeaf (packLeafNodeModel c3 c4 c6 c7) s2 with
          | none => .inr none
          | some (rSw, s3) =>
            match callLeaf (packLeafNodeModel c4 c5 c7 c8) s3 with
            | none => .inr none
            | some (rSe, s4) =>
              .inl (some {
                st with
                pc := st.pc + 1
                stack := .i64 (packLeafNodeModel rNw rNe rSw rSe) :: rest
                heap := s4.heap
                jvmHeap := s4.jvmHeap
              })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeCellStateKt" =>
    match method, desc, st.stack with
    | "expandCentered",
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        .heapRef r :: rest =>
      match st.jvmHeap.readField? (.heapRef r) "offset", st.jvmHeap.readField? (.heapRef r) "macroCell" with
      | some (.i64 off), some (.ext (.macroCell m)) =>
        let delta := Algorithm.expandOffsetDeltaUInt m.level
        let newOff := hlsIntOffsetPlus off (hlsPackCoord32 delta delta)
        let newMc := Algorithm.expandCentered m
        let (addr, h') := st.jvmHeap.allocFast (.instance "com/alexvanyo/composelife/model/HashLifeCellState"
          [("offset", .i64 newOff), ("macroCell", .ext (.macroCell newMc))])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithmKt" =>
    match method, desc, st.stack with
    | "access$centeredSubnode", "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        mc :: rest =>
      match hlsCall sub 15 HashLifeAlgorithmKt_access_centeredSubnode_prog
          (hlStepInitState [(0, mc)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "centeredSubnode", "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        mc :: rest =>
      match hlsCall sub 90 HashLifeAlgorithmKt_centeredSubnode_1_prog
          (hlStepInitState [(0, mc)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$centeredHorizontalSubnode",
        "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        e :: w :: rest =>
      match hlsCall sub 15 HashLifeAlgorithmKt_access_centeredHorizontalSubnode_prog
          (hlStepInitState [(0, w), (1, e)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "centeredHorizontalSubnode",
        "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        e :: w :: rest =>
      match hlsCall sub 90 HashLifeAlgorithmKt_centeredHorizontalSubnode_1_prog
          (hlStepInitState [(0, w), (1, e)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$centeredVerticalSubnode",
        "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        s :: n :: rest =>
      match hlsCall sub 15 HashLifeAlgorithmKt_access_centeredVerticalSubnode_prog
          (hlStepInitState [(0, n), (1, s)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "centeredVerticalSubnode",
        "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        s :: n :: rest =>
      match hlsCall sub 90 HashLifeAlgorithmKt_centeredVerticalSubnode_1_prog
          (hlStepInitState [(0, n), (1, s)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$centeredSubSubnode", "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        mc :: rest =>
      match hlsCall sub 15 HashLifeAlgorithmKt_access_centeredSubSubnode_prog
          (hlStepInitState [(0, mc)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "centeredSubSubnode", "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        mc :: rest =>
      match hlsCall sub 25 HashLifeAlgorithmKt_centeredSubSubnode_prog
          (hlStepInitState [(0, mc)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$getLevel4NodeMap$p", "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/ObjectLongCache;",
        self :: rest =>
      match hlsCall sub 10 HashLifeAlgorithm_access_getLevel4NodeMap_p_prog
          (hlStepInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getCellNodeMap$p", "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/Cache;",
        self :: rest =>
      match hlsCall sub 10 HashLifeAlgorithm_access_getCellNodeMap_p_prog
          (hlStepInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$computeNextGenerationMemoized-VKZWuLQ", "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;J)I",
        leaf :: self :: rest =>
      match hlsCall sub 15 HashLifeAlgorithm_access_computeNextGenerationMemoized_prog
          (hlStepInitState [(0, self), (1, leaf)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "makeCanonical$default",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell;",
        marker :: mask :: uc :: m :: self :: rest =>
      match hlsCall sub 25 HashLifeAlgorithm_makeCanonical_default_prog
          (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$makeCanonical",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Z)Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;",
        uc :: m :: self :: rest =>
      match hlsCall sub 15 HashLifeAlgorithm_access_makeCanonical_prog
          (hlStepInitState [(0, self), (1, m), (2, uc)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "makeCanonical$default",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;",
        marker :: mask :: uc :: m :: self :: rest =>
      match hlsCall sub 25 HashLifeAlgorithm_makeCanonical_default_1_prog
          (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$makeCanonical",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Z)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;",
        uc :: m :: self :: rest =>
      match hlsCall sub 15 HashLifeAlgorithm_access_makeCanonical_1_prog
          (hlStepInitState [(0, self), (1, m), (2, uc)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "makeCanonical$default",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;",
        marker :: mask :: uc :: m :: self :: rest =>
      match hlsCall sub 25 HashLifeAlgorithm_makeCanonical_default_2_prog
          (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "computeNextGeneration-ZIaKswc$default",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;ZILjava/lang/Object;)J",
        marker :: mask :: uc :: m :: self :: rest =>
      match hlsCall sub 25 HashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
          (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "computeNextGeneration$default",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell;",
        marker :: mask :: uc :: m :: self :: rest =>
      match hlsCall sub 25 HashLifeAlgorithm_computeNextGeneration_default_prog
          (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$computeNextGenerationImpl",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        cs :: self :: rest =>
      match hlsCall sub 15 HashLifeAlgorithm_access_computeNextGenerationImpl_prog
          (hlStepInitState [(0, self), (1, cs)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

private def hlsStepInvokeVirtual (sub : Jvm.JvmHooks HlStepExt HlStepHeap)
    (st : HlStepState) (cls method desc : String) :
    Sum (Option HlStepState) (Option HlStepVal) :=
  match cls with
  | "androidx/tracing/Tracer" =>
    match method, desc, st.stack with
    | "isCategoryEnabled", "(Ljava/lang/String;)Z", _ :: .ext .tracer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/Equivalence$Wrapper" =>
    match method, desc, st.stack with
    | "getValue", "()Ljava/lang/Object;", .ext (.wrapper m) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell m) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell" =>
    match method, desc, st.stack with
    | "level-pVg5ArA", "()I", .ext (.macroCell m) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 m.level :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node" =>
    match method, desc, st.stack with
    | "getNw-s-VKNKU", "()J", .ext (.macroCell (.level4Node _ nw _ _ _)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 nw :: rest })
    | "getNe-s-VKNKU", "()J", .ext (.macroCell (.level4Node _ _ ne _ _)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 ne :: rest })
    | "getSw-s-VKNKU", "()J", .ext (.macroCell (.level4Node _ _ _ sw _)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 sw :: rest })
    | "getSe-s-VKNKU", "()J", .ext (.macroCell (.level4Node _ _ _ _ se)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 se :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node$Companion" =>
    match method, desc, st.stack with
    | "invoke-2jIhpxI", "(JJJJ)Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;",
        .i64 se :: .i64 sw :: .i64 ne :: .i64 nw :: .ext .l4Companion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell (Algorithm.makeLevel4Node nw ne sw se)) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$CellNode" =>
    match method, desc, st.stack with
    | "level-pVg5ArA", "()I", .ext (.macroCell m) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 m.level :: rest })
    | "size-s-VKNKU", "()J", .ext (.macroCell m) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 m.size :: rest })
    | "centeredSubSubnodeSize-s-VKNKU", "()J", .ext (.macroCell m) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (Algorithm.centeredSubSubnodeSizeFast m) :: rest })
    | "getNw", "()Lcom/alexvanyo/composelife/model/MacroCell;", .ext (.macroCell (.cellNode _ nw _ _ _)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell nw) :: rest })
    | "getNe", "()Lcom/alexvanyo/composelife/model/MacroCell;", .ext (.macroCell (.cellNode _ _ ne _ _)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell ne) :: rest })
    | "getSw", "()Lcom/alexvanyo/composelife/model/MacroCell;", .ext (.macroCell (.cellNode _ _ _ sw _)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell sw) :: rest })
    | "getSe", "()Lcom/alexvanyo/composelife/model/MacroCell;", .ext (.macroCell (.cellNode _ _ _ _ se)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell se) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$CellNode$Companion" =>
    match method, desc, st.stack with
    | "invoke", "(Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;",
        .ext (.macroCell se) :: .ext (.macroCell sw) :: .ext (.macroCell ne) :: .ext (.macroCell nw) :: .ext .cellCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell (Algorithm.makeCellNode nw ne sw se)) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeCellState" =>
    match method, desc, st.stack with
    | "getOffset-nOcc-ac", "()J", .heapRef r :: rest =>
      match st.jvmHeap.readField? (.heapRef r) "offset" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getMacroCell", "()Lcom/alexvanyo/composelife/model/MacroCell;", .heapRef r :: rest =>
      match st.jvmHeap.readField? (.heapRef r) "macroCell" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/Cache" =>
    match method, desc, st.stack with
    | "getMap", "()Ljava/util/Map;", .ext (.cache tag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mapObj tag) :: rest })
    | "get", "(Ljava/lang/Object;)Ljava/lang/Object;", .ext (.macroCell m) :: .ext (.cache "canonL4") :: rest =>
      match hlsAssocLookup st.heap.caches.canonL4 m with
      | some v => .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell v) :: rest })
      | none =>
        match hlsCall sub 30 HashLifeAlgorithm_canonicalLevel4NodeMap_lambda_0_prog
            (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] st.heap st.jvmHeap) with
        | some (.ext (.macroCell v), s') =>
          let c' := { s'.heap.caches with canonL4 := (m, v) :: s'.heap.caches.canonL4 }
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .ext (.macroCell v) :: rest
            heap := { s'.heap with caches := c' }
            jvmHeap := s'.jvmHeap
          })
        | _ => .inr none
    | "get", "(Ljava/lang/Object;)Ljava/lang/Object;", .ext (.wrapper m) :: .ext (.cache "canonCell") :: rest =>
      match hlsAssocLookup st.heap.caches.canonCell m with
      | some v => .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell v) :: rest })
      | none =>
        match hlsCall sub 120 HashLifeAlgorithm_canonicalCellNodeMap_lambda_0_prog
            (hlStepInitState [(0, .ext .algo), (1, .ext (.wrapper m))] st.heap st.jvmHeap) with
        | some (.ext (.macroCell v), s') =>
          let c' := { s'.heap.caches with canonCell := (m, v) :: s'.heap.caches.canonCell }
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .ext (.macroCell v) :: rest
            heap := { s'.heap with caches := c' }
            jvmHeap := s'.jvmHeap
          })
        | _ => .inr none
    | "get", "(Ljava/lang/Object;)Ljava/lang/Object;", .ext (.wrapper m) :: .ext (.cache "cellStep") :: rest =>
      match hlsAssocLookup st.heap.caches.cellStep m with
      | some v => .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell v) :: rest })
      | none =>
        match hlsCall sub 960 HashLifeAlgorithm_cellNodeMap_lambda_0_prog
            (hlStepInitState [(0, .ext .algo), (1, .ext (.wrapper m))] st.heap st.jvmHeap) with
        | some (.ext (.macroCell v), s') =>
          let c' := { s'.heap.caches with cellStep := (m, v) :: s'.heap.caches.cellStep }
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .ext (.macroCell v) :: rest
            heap := { s'.heap with caches := c' }
            jvmHeap := s'.jvmHeap
          })
        | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ObjectLongCache" =>
    match method, desc, st.stack with
    | "get-I7RO_PI", "(Ljava/lang/Object;)J", .ext (.macroCell m) :: .ext (.cache "l4Step") :: rest =>
      match hlsAssocLookup st.heap.caches.l4Step m with
      | some v => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
      | none =>
        match hlsCall sub 140 HashLifeAlgorithm_level4NodeMap_lambda_0_prog
            (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] st.heap st.jvmHeap) with
        | some (.boxedULong v, s') =>
          let c' := { s'.heap.caches with l4Step := (m, v) :: s'.heap.caches.l4Step }
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .i64 v :: rest
            heap := { s'.heap with caches := c' }
            jvmHeap := s'.jvmHeap
          })
        | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LongIntCache" =>
    match method, desc, st.stack with
    | "get-VKZWuLQ", "(J)I", .i64 w :: .ext (.cache "leafStep") :: rest =>
      match hlsAssocLookup st.heap.caches.leafStep w with
      | some v => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
      | none =>
        match hlsCall sub 20 HashLifeAlgorithm_leafNodeMap_lambda_0_prog
            (hlStepInitState [(0, .boxedULong w)] st.heap st.jvmHeap) with
        | some (.i32 v, s') =>
          let c' := { s'.heap.caches with leafStep := (w, v) :: s'.heap.caches.leafStep }
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .i32 v :: rest
            heap := { s'.heap with caches := c' }
            jvmHeap := s'.jvmHeap
          })
        | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

private def hlsStepInvokeInterface (st : HlStepState) (cls method desc : String) :
    Sum (Option HlStepState) (Option HlStepVal) :=
  match cls with
  | "java/lang/AutoCloseable" =>
    match method, desc, st.stack with
    | "close", "()V", _ :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with closedTraceCount := st.heap.closedTraceCount + 1 }
      })
    | _, _, _ => .inr none
  | "java/util/Map" =>
    match method, desc, st.stack with
    | "get", "(Ljava/lang/Object;)Ljava/lang/Object;", .ext (.wrapper m) :: .ext (.mapObj "canonCell") :: rest =>
      let rv := match hlsAssocLookup st.heap.caches.canonCell m with
        | some v => .ext (.macroCell v)
        | none => .null
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Single-step non-recursive wrapper for `hlStepHooks`: parameterizing over an abstract `sub`
keeps all recursive `Jvm.runJvmRes sub ...` calls completely stuck during `hls_step`! -/
def hlStepHooksOf (sub : Jvm.JvmHooks HlStepExt HlStepHeap) : Jvm.JvmHooks HlStepExt HlStepHeap :=
  { isSubtypeOf := hlsIsSubtypeOf
  , checkInstanceOf := hlsCheckInstanceOf
  , checkCast := hlsCheckCast
  , resolveStatic := hlsResolveStatic
  , stepNewClass := fun st cls =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  , stepGetField := hlsStepGetField
  , stepInvokeSpecial := hlsStepInvokeSpecial sub
  , stepInvokeStatic := hlsStepInvokeStatic sub
  , stepInvokeVirtual := hlsStepInvokeVirtual sub
  , stepInvokeInterface := hlsStepInvokeInterface }

/-- Full recursive JVM execution hooks for `HashLifeAlgorithm` + `HashLifeAlgorithmKt`,
running the **real lifted bytecode** of `makeCanonical`, `computeNextGeneration` (Leaf, Level4,
CellNode, HashLifeCellState), `computeNextGenerationImpl`, all 5 cache-miss lambdas, and all
centered subnode extractors against explicit association-list caches `HlStepCaches`. -/
def hlStepHooks : Nat → Jvm.JvmHooks HlStepExt HlStepHeap
  | 0 =>
    { isSubtypeOf := hlsIsSubtypeOf
    , checkInstanceOf := hlsCheckInstanceOf
    , checkCast := hlsCheckCast }
  | recDepth + 1 => hlStepHooksOf (hlStepHooks recDepth)

local instance (sub : Jvm.JvmHooks HlStepExt HlStepHeap) : Jvm.HasDefaultIsZero (hlStepHooksOf sub) := ⟨rfl⟩

local instance (n : Nat) : Jvm.HasDefaultIsZero (hlStepHooks n) := by
  cases n <;> exact ⟨rfl⟩

/-! #### 3.0: Zero-Unfolding Fast Stepper Lemmas -/

private theorem hls_runFast_invokevirtual {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {pc : Nat} {rest : List Jvm.JvmInstr} {stk stk' : List (Jvm.JvmVal Ext)}
    {locs locs' : Nat → Jvm.JvmVal Ext} {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap}
    {cls method desc : String}
    (hstep : Jvm.stepInvokeVirtualGeneric hooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokevirtual cls method desc :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch hooks fuel prog pc _ rest ⟨pc, stk, locs, jh, hp⟩ rfl (by simp)]
  dsimp only [Jvm.stepInstr]
  rw [hstep]
  simp

private theorem hls_runFast_invokestatic {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {pc : Nat} {rest : List Jvm.JvmInstr} {stk stk' : List (Jvm.JvmVal Ext)}
    {locs locs' : Nat → Jvm.JvmVal Ext} {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap}
    {cls method desc : String}
    (hstep : Jvm.stepInvokeStaticGeneric hooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokestatic cls method desc :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch hooks fuel prog pc _ rest ⟨pc, stk, locs, jh, hp⟩ rfl (by simp)]
  dsimp only [Jvm.stepInstr]
  rw [hstep]
  simp

private theorem hls_runFast_invokespecial {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {pc : Nat} {rest : List Jvm.JvmInstr} {stk stk' : List (Jvm.JvmVal Ext)}
    {locs locs' : Nat → Jvm.JvmVal Ext} {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap}
    {cls method desc : String}
    (hstep : Jvm.stepInvokeSpecialGeneric hooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokespecial cls method desc :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch hooks fuel prog pc _ rest ⟨pc, stk, locs, jh, hp⟩ rfl (by simp)]
  dsimp only [Jvm.stepInstr]
  rw [hstep]
  simp

private theorem hls_runFast_invokeinterface {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {pc : Nat} {rest : List Jvm.JvmInstr} {stk stk' : List (Jvm.JvmVal Ext)}
    {locs locs' : Nat → Jvm.JvmVal Ext} {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap}
    {cls method desc : String}
    (hstep : Jvm.stepInvokeInterfaceGeneric hooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokeinterface cls method desc :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch hooks fuel prog pc _ rest ⟨pc, stk, locs, jh, hp⟩ rfl (by simp)]
  dsimp only [Jvm.stepInstr]
  rw [hstep]
  simp

private theorem hls_runFastH_step_nonbranch {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat)
    (instr : Jvm.JvmInstr) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (hbr : Jvm.isBranchInstr instr = false) (hno : instr ≠ .athrow)
    (hstep : Jvm.stepInstr hooks instr { st with pc := pc } = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) (fuel + 1) prog pc (instr :: rest) st =
      Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) fuel prog (pc + 1) rest st' := by
  cases instr <;> simp [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr] at hbr hno ⊢ <;>
    (rw [hstep]; simp [hpc])

private theorem hls_runFastH_invokevirtual {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {handlers : List Jvm.JvmExceptionHandler}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {pc : Nat} {rest : List Jvm.JvmInstr}
    {stk stk' : List (Jvm.JvmVal Ext)} {locs locs' : Nat → Jvm.JvmVal Ext}
    {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap} {cls method desc : String}
    (hstep : Jvm.stepInvokeVirtualGeneric hooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) (fuel + 1) prog pc (.invokevirtual cls method desc :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) fuel prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ :=
  hls_runFastH_step_nonbranch hooks handlers fuel prog pc _ rest ⟨pc, stk, locs, jh, hp⟩ ⟨pc + 1, stk', locs', jh', hp'⟩ rfl (by simp) hstep rfl

private theorem hls_runFastH_invokestatic {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {handlers : List Jvm.JvmExceptionHandler}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {pc : Nat} {rest : List Jvm.JvmInstr}
    {stk stk' : List (Jvm.JvmVal Ext)} {locs locs' : Nat → Jvm.JvmVal Ext}
    {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap} {cls method desc : String}
    (hstep : Jvm.stepInvokeStaticGeneric hooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) (fuel + 1) prog pc (.invokestatic cls method desc :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) fuel prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ :=
  hls_runFastH_step_nonbranch hooks handlers fuel prog pc _ rest ⟨pc, stk, locs, jh, hp⟩ ⟨pc + 1, stk', locs', jh', hp'⟩ rfl (by simp) hstep rfl

private theorem hls_runFastH_invokespecial {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {handlers : List Jvm.JvmExceptionHandler}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {pc : Nat} {rest : List Jvm.JvmInstr}
    {stk stk' : List (Jvm.JvmVal Ext)} {locs locs' : Nat → Jvm.JvmVal Ext}
    {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap} {cls method desc : String}
    (hstep : Jvm.stepInvokeSpecialGeneric hooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) (fuel + 1) prog pc (.invokespecial cls method desc :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) fuel prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ :=
  hls_runFastH_step_nonbranch hooks handlers fuel prog pc _ rest ⟨pc, stk, locs, jh, hp⟩ ⟨pc + 1, stk', locs', jh', hp'⟩ rfl (by simp) hstep rfl

private theorem hls_runFastH_invokeinterface {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {handlers : List Jvm.JvmExceptionHandler}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {pc : Nat} {rest : List Jvm.JvmInstr}
    {stk stk' : List (Jvm.JvmVal Ext)} {locs locs' : Nat → Jvm.JvmVal Ext}
    {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap} {cls method desc : String}
    (hstep : Jvm.stepInvokeInterfaceGeneric hooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) (fuel + 1) prog pc (.invokeinterface cls method desc :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) fuel prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ :=
  hls_runFastH_step_nonbranch hooks handlers fuel prog pc _ rest ⟨pc, stk, locs, jh, hp⟩ ⟨pc + 1, stk', locs', jh', hp'⟩ rfl (by simp) hstep rfl

/-- Monotonicity of `JvmHeap` across allocations on fresh addresses: every previously allocated
object remains readable at the same address with the same fields, and `statics` is unchanged. -/
def HlHeapExtends (h1 h2 : Jvm.JvmHeap HlStepExt) : Prop :=
  (∀ a obj, h1.get? a = some obj → h2.get? a = some obj) ∧ h1.statics = h2.statics

theorem HlHeapExtends.refl (h : Jvm.JvmHeap HlStepExt) : HlHeapExtends h h :=
  ⟨fun _ _ hx => hx, rfl⟩

theorem HlHeapExtends.trans {h1 h2 h3 : Jvm.JvmHeap HlStepExt}
    (h12 : HlHeapExtends h1 h2) (h23 : HlHeapExtends h2 h3) : HlHeapExtends h1 h3 :=
  ⟨fun a obj ha => h23.1 a obj (h12.1 a obj ha), h12.2.trans h23.2⟩

theorem HlHeapExtends.readField_eq {h1 h2 : Jvm.JvmHeap HlStepExt}
    (hext : HlHeapExtends h1 h2) {addr : Nat} {fld : String} {v : HlStepVal}
    (hr : h1.readField? (.heapRef addr) fld = some v) :
    h2.readField? (.heapRef addr) fld = some v := by
  cases h1 with | mk objs1 stat1 =>
  cases h2 with | mk objs2 stat2 =>
  unfold Jvm.JvmHeap.readField? at hr ⊢
  dsimp only at hr ⊢
  cases hg : objs1.toList[addr]? with
  | none => rw [hg] at hr; cases hr
  | some obj =>
    have hg1 : Jvm.JvmHeap.get? ⟨objs1, stat1⟩ addr = some obj := by
      unfold Jvm.JvmHeap.get?; simpa using hg
    have hg2 : objs2.toList[addr]? = some obj := by
      have h := hext.1 addr obj hg1
      unfold Jvm.JvmHeap.get? at h
      simpa using h
    rw [hg] at hr
    rw [hg2]
    exact hr

private theorem hls_heapExtends_allocFast (h : Jvm.JvmHeap HlStepExt) (obj : Jvm.HeapObj HlStepExt) :
    HlHeapExtends h (h.allocFast obj).2 := by
  cases h with | mk objs stat =>
  refine ⟨fun a o ha => ?_, rfl⟩
  unfold Jvm.JvmHeap.get? at ha ⊢
  unfold Jvm.JvmHeap.allocFast
  dsimp only at ha ⊢
  have hlt : a < objs.toList.length := by
    have : objs.toList[a]? = some o := by simpa using ha
    exact (List.getElem?_eq_some_iff.mp this).1
  have hmem : objs.toList[a]? = some o := by simpa using ha
  simpa [List.getElem?_append_left hlt] using hmem

private theorem hls_heapExtends_setFast_fresh (h : Jvm.JvmHeap HlStepExt)
    (obj1 obj2 : Jvm.HeapObj HlStepExt) :
    HlHeapExtends h ((h.allocFast obj1).2.setFast (h.allocFast obj1).1 obj2) := by
  cases h with | mk objs stat =>
  refine ⟨fun a o ha => ?_, rfl⟩
  unfold Jvm.JvmHeap.get? at ha ⊢
  unfold Jvm.JvmHeap.allocFast Jvm.JvmHeap.setFast
  dsimp only at ha ⊢
  have hmem : objs.toList[a]? = some o := by simpa using ha
  have hlt : a < objs.toList.length := (List.getElem?_eq_some_iff.mp hmem).1
  have hne : objs.toList.length ≠ a := by omega
  simpa [List.getElem?_set_ne hne, List.getElem?_append_left hlt] using hmem

/-! #### 3.0.1: Zero-Unfolding Hook Dispatch Lemmas (Irreducible `hlsCall` + O(1) Kernel Matching) -/

private theorem hls_cache_leafStep_hit {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap}
    {w : UInt64} {v : UInt32} {rest : List HlStepVal}
    (hlook : hlsAssocLookup hp.caches.leafStep w = some v) :
    Jvm.stepInvokeVirtualGeneric (hlStepHooksOf sub)
      ⟨pc, .i64 w :: .ext (.cache "leafStep") :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LongIntCache" "get-VKZWuLQ" "(J)I" =
    .inl (some ⟨pc + 1, .i32 v :: rest, locs, jh, hp⟩) := by
  change ((match hlsAssocLookup hp.caches.leafStep w with
    | some v => .inl (some ⟨pc + 1, .i32 v :: rest, locs, jh, hp⟩)
    | none => _) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlook]

private theorem hls_cache_leafStep_miss {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {s' : HlStepState}
    {w : UInt64} {v : UInt32} {rest : List HlStepVal}
    (hlook : hlsAssocLookup hp.caches.leafStep w = none)
    (hlam : Jvm.runJvmRes sub 20 HashLifeAlgorithm_leafNodeMap_lambda_0_prog
      (hlStepInitState [(0, .boxedULong w)] hp jh) = some (.i32 v, s')) :
    Jvm.stepInvokeVirtualGeneric (hlStepHooksOf sub)
      ⟨pc, .i64 w :: .ext (.cache "leafStep") :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LongIntCache" "get-VKZWuLQ" "(J)I" =
    .inl (some ⟨pc + 1, .i32 v :: rest, locs, s'.jvmHeap,
      { s'.heap with caches := { s'.heap.caches with leafStep := (w, v) :: s'.heap.caches.leafStep } }⟩) := by
  change ((match hlsAssocLookup hp.caches.leafStep w with
    | some _ => _
    | none => match hlsCall sub 20 HashLifeAlgorithm_leafNodeMap_lambda_0_prog
        (hlStepInitState [(0, .boxedULong w)] hp jh) with
      | some (.i32 v, s') =>
        let c' := { s'.heap.caches with leafStep := (w, v) :: s'.heap.caches.leafStep }
        .inl (some ⟨pc + 1, .i32 v :: rest, locs, s'.jvmHeap, { s'.heap with caches := c' }⟩)
      | _ => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlook, hlsCall_eq, hlam]

private theorem hls_cache_canonL4_hit {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap}
    {m v : Algorithm.MacroCell} {rest : List HlStepVal}
    (hlook : hlsAssocLookup hp.caches.canonL4 m = some v) :
    Jvm.stepInvokeVirtualGeneric (hlStepHooksOf sub)
      ⟨pc, .ext (.macroCell m) :: .ext (.cache "canonL4") :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/Cache" "get" "(Ljava/lang/Object;)Ljava/lang/Object;" =
    .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩) := by
  change ((match hlsAssocLookup hp.caches.canonL4 m with
    | some v => .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩)
    | none => _) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlook]

private theorem hls_cache_canonL4_miss {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {s' : HlStepState}
    {m v : Algorithm.MacroCell} {rest : List HlStepVal}
    (hlook : hlsAssocLookup hp.caches.canonL4 m = none)
    (hlam : Jvm.runJvmRes sub 30 HashLifeAlgorithm_canonicalLevel4NodeMap_lambda_0_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) =
      some (.ext (.macroCell v), s')) :
    Jvm.stepInvokeVirtualGeneric (hlStepHooksOf sub)
      ⟨pc, .ext (.macroCell m) :: .ext (.cache "canonL4") :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/Cache" "get" "(Ljava/lang/Object;)Ljava/lang/Object;" =
    .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, s'.jvmHeap,
      { s'.heap with caches := { s'.heap.caches with canonL4 := (m, v) :: s'.heap.caches.canonL4 } }⟩) := by
  change ((match hlsAssocLookup hp.caches.canonL4 m with
    | some _ => _
    | none => match hlsCall sub 30 HashLifeAlgorithm_canonicalLevel4NodeMap_lambda_0_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) with
      | some (.ext (.macroCell v), s') =>
        let c' := { s'.heap.caches with canonL4 := (m, v) :: s'.heap.caches.canonL4 }
        .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, s'.jvmHeap, { s'.heap with caches := c' }⟩)
      | _ => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlook, hlsCall_eq, hlam]

private theorem hls_cache_canonCell_hit {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap}
    {m v : Algorithm.MacroCell} {rest : List HlStepVal}
    (hlook : hlsAssocLookup hp.caches.canonCell m = some v) :
    Jvm.stepInvokeVirtualGeneric (hlStepHooksOf sub)
      ⟨pc, .ext (.wrapper m) :: .ext (.cache "canonCell") :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/Cache" "get" "(Ljava/lang/Object;)Ljava/lang/Object;" =
    .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩) := by
  change ((match hlsAssocLookup hp.caches.canonCell m with
    | some v => .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩)
    | none => _) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlook]

private theorem hls_cache_canonCell_miss {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {s' : HlStepState}
    {m v : Algorithm.MacroCell} {rest : List HlStepVal}
    (hlook : hlsAssocLookup hp.caches.canonCell m = none)
    (hlam : Jvm.runJvmRes sub 120 HashLifeAlgorithm_canonicalCellNodeMap_lambda_0_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.wrapper m))] hp jh) =
      some (.ext (.macroCell v), s')) :
    Jvm.stepInvokeVirtualGeneric (hlStepHooksOf sub)
      ⟨pc, .ext (.wrapper m) :: .ext (.cache "canonCell") :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/Cache" "get" "(Ljava/lang/Object;)Ljava/lang/Object;" =
    .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, s'.jvmHeap,
      { s'.heap with caches := { s'.heap.caches with canonCell := (m, v) :: s'.heap.caches.canonCell } }⟩) := by
  change ((match hlsAssocLookup hp.caches.canonCell m with
    | some _ => _
    | none => match hlsCall sub 120 HashLifeAlgorithm_canonicalCellNodeMap_lambda_0_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.wrapper m))] hp jh) with
      | some (.ext (.macroCell v), s') =>
        let c' := { s'.heap.caches with canonCell := (m, v) :: s'.heap.caches.canonCell }
        .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, s'.jvmHeap, { s'.heap with caches := c' }⟩)
      | _ => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlook, hlsCall_eq, hlam]

private theorem hls_cache_cellStep_hit {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap}
    {m v : Algorithm.MacroCell} {rest : List HlStepVal}
    (hlook : hlsAssocLookup hp.caches.cellStep m = some v) :
    Jvm.stepInvokeVirtualGeneric (hlStepHooksOf sub)
      ⟨pc, .ext (.wrapper m) :: .ext (.cache "cellStep") :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/Cache" "get" "(Ljava/lang/Object;)Ljava/lang/Object;" =
    .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩) := by
  change ((match hlsAssocLookup hp.caches.cellStep m with
    | some v => .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩)
    | none => _) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlook]

private theorem hls_cache_cellStep_miss {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {s' : HlStepState}
    {m v : Algorithm.MacroCell} {rest : List HlStepVal}
    (hlook : hlsAssocLookup hp.caches.cellStep m = none)
    (hlam : Jvm.runJvmRes sub 960 HashLifeAlgorithm_cellNodeMap_lambda_0_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.wrapper m))] hp jh) =
      some (.ext (.macroCell v), s')) :
    Jvm.stepInvokeVirtualGeneric (hlStepHooksOf sub)
      ⟨pc, .ext (.wrapper m) :: .ext (.cache "cellStep") :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/Cache" "get" "(Ljava/lang/Object;)Ljava/lang/Object;" =
    .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, s'.jvmHeap,
      { s'.heap with caches := { s'.heap.caches with cellStep := (m, v) :: s'.heap.caches.cellStep } }⟩) := by
  change ((match hlsAssocLookup hp.caches.cellStep m with
    | some _ => _
    | none => match hlsCall sub 960 HashLifeAlgorithm_cellNodeMap_lambda_0_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.wrapper m))] hp jh) with
      | some (.ext (.macroCell v), s') =>
        let c' := { s'.heap.caches with cellStep := (m, v) :: s'.heap.caches.cellStep }
        .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, s'.jvmHeap, { s'.heap with caches := c' }⟩)
      | _ => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlook, hlsCall_eq, hlam]

private theorem hls_cache_l4Step_hit {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap}
    {m : Algorithm.MacroCell} {v : UInt64} {rest : List HlStepVal}
    (hlook : hlsAssocLookup hp.caches.l4Step m = some v) :
    Jvm.stepInvokeVirtualGeneric (hlStepHooksOf sub)
      ⟨pc, .ext (.macroCell m) :: .ext (.cache "l4Step") :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/ObjectLongCache" "get-I7RO_PI" "(Ljava/lang/Object;)J" =
    .inl (some ⟨pc + 1, .i64 v :: rest, locs, jh, hp⟩) := by
  change ((match hlsAssocLookup hp.caches.l4Step m with
    | some v => .inl (some ⟨pc + 1, .i64 v :: rest, locs, jh, hp⟩)
    | none => _) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlook]

private theorem hls_cache_l4Step_miss {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {s' : HlStepState}
    {m : Algorithm.MacroCell} {v : UInt64} {rest : List HlStepVal}
    (hlook : hlsAssocLookup hp.caches.l4Step m = none)
    (hlam : Jvm.runJvmRes sub 140 HashLifeAlgorithm_level4NodeMap_lambda_0_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) =
      some (.boxedULong v, s')) :
    Jvm.stepInvokeVirtualGeneric (hlStepHooksOf sub)
      ⟨pc, .ext (.macroCell m) :: .ext (.cache "l4Step") :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/ObjectLongCache" "get-I7RO_PI" "(Ljava/lang/Object;)J" =
    .inl (some ⟨pc + 1, .i64 v :: rest, locs, s'.jvmHeap,
      { s'.heap with caches := { s'.heap.caches with l4Step := (m, v) :: s'.heap.caches.l4Step } }⟩) := by
  change ((match hlsAssocLookup hp.caches.l4Step m with
    | some _ => _
    | none => match hlsCall sub 140 HashLifeAlgorithm_level4NodeMap_lambda_0_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) with
      | some (.boxedULong v, s') =>
        let c' := { s'.heap.caches with l4Step := (m, v) :: s'.heap.caches.l4Step }
        .inl (some ⟨pc + 1, .i64 v :: rest, locs, s'.jvmHeap, { s'.heap with caches := c' }⟩)
      | _ => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlook, hlsCall_eq, hlam]

private theorem hls_map_get_canonCell_hit {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap}
    {m v : Algorithm.MacroCell} {rest : List HlStepVal}
    (hlook : hlsAssocLookup hp.caches.canonCell m = some v) :
    Jvm.stepInvokeInterfaceGeneric (hlStepHooksOf sub)
      ⟨pc, .ext (.wrapper m) :: .ext (.mapObj "canonCell") :: rest, locs, jh, hp⟩
      "java/util/Map" "get" "(Ljava/lang/Object;)Ljava/lang/Object;" =
    .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩) := by
  change ((.inl (some ⟨pc + 1, (match hlsAssocLookup hp.caches.canonCell m with
    | some v => .ext (.macroCell v) | none => .null) :: rest, locs, jh, hp⟩)) :
    Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlook]

private theorem hls_map_get_canonCell_miss {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap}
    {m : Algorithm.MacroCell} {rest : List HlStepVal}
    (hlook : hlsAssocLookup hp.caches.canonCell m = none) :
    Jvm.stepInvokeInterfaceGeneric (hlStepHooksOf sub)
      ⟨pc, .ext (.wrapper m) :: .ext (.mapObj "canonCell") :: rest, locs, jh, hp⟩
      "java/util/Map" "get" "(Ljava/lang/Object;)Ljava/lang/Object;" =
    .inl (some ⟨pc + 1, .null :: rest, locs, jh, hp⟩) := by
  change ((.inl (some ⟨pc + 1, (match hlsAssocLookup hp.caches.canonCell m with
    | some v => .ext (.macroCell v) | none => .null) :: rest, locs, jh, hp⟩)) :
    Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlook]

private theorem hls_call_makeCanonical_0 {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self m uc rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmResWithHandlers sub HashLifeAlgorithm_makeCanonical_handlers (fun _ _ => none)
      120 HashLifeAlgorithm_makeCanonical_prog
      (hlStepInitState [(0, self), (1, m), (2, uc)] hp jh) = some (.returned rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric (hlStepHooksOf sub)
      ⟨pc, uc :: m :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "makeCanonical"
      "(Lcom/alexvanyo/composelife/model/MacroCell;Z)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCallH sub HashLifeAlgorithm_makeCanonical_handlers (fun _ _ => none)
      120 HashLifeAlgorithm_makeCanonical_prog
      (hlStepInitState [(0, self), (1, m), (2, uc)] hp jh) with
    | some (.returned rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | _ => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCallH_eq, hrun]

private theorem hls_call_makeCanonical_1 {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self m uc rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 20 HashLifeAlgorithm_makeCanonical_1_prog
      (hlStepInitState [(0, self), (1, m), (2, uc)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric (hlStepHooksOf sub)
      ⟨pc, uc :: m :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "makeCanonical"
      "(Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Z)Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 20 HashLifeAlgorithm_makeCanonical_1_prog
      (hlStepInitState [(0, self), (1, m), (2, uc)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_makeCanonical_2 {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self m uc rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 110 HashLifeAlgorithm_makeCanonical_2_prog
      (hlStepInitState [(0, self), (1, m), (2, uc)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric (hlStepHooksOf sub)
      ⟨pc, uc :: m :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "makeCanonical"
      "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Z)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 110 HashLifeAlgorithm_makeCanonical_2_prog
      (hlStepInitState [(0, self), (1, m), (2, uc)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_makeCanonical_default {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self m uc mask marker rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 25 HashLifeAlgorithm_makeCanonical_default_prog
      (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, marker :: mask :: uc :: m :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "makeCanonical$default"
      "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 25 HashLifeAlgorithm_makeCanonical_default_prog
      (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_makeCanonical_default_1 {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self m uc mask marker rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 25 HashLifeAlgorithm_makeCanonical_default_1_prog
      (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, marker :: mask :: uc :: m :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "makeCanonical$default"
      "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 25 HashLifeAlgorithm_makeCanonical_default_1_prog
      (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_makeCanonical_default_2 {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self m uc mask marker rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 25 HashLifeAlgorithm_makeCanonical_default_2_prog
      (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, marker :: mask :: uc :: m :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "makeCanonical$default"
      "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 25 HashLifeAlgorithm_makeCanonical_default_2_prog
      (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_access_makeCanonical {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self m uc rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 15 HashLifeAlgorithm_access_makeCanonical_prog
      (hlStepInitState [(0, self), (1, m), (2, uc)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, uc :: m :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "access$makeCanonical"
      "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Z)Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 15 HashLifeAlgorithm_access_makeCanonical_prog
      (hlStepInitState [(0, self), (1, m), (2, uc)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_access_makeCanonical_1 {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self m uc rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 15 HashLifeAlgorithm_access_makeCanonical_1_prog
      (hlStepInitState [(0, self), (1, m), (2, uc)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, uc :: m :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "access$makeCanonical"
      "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Z)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 15 HashLifeAlgorithm_access_makeCanonical_1_prog
      (hlStepInitState [(0, self), (1, m), (2, uc)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_computeNextGen_l4 {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self m uc rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmResWithHandlers sub HashLifeAlgorithm_computeNextGeneration_handlers (fun _ _ => none)
      120 HashLifeAlgorithm_computeNextGeneration_prog
      (hlStepInitState [(0, self), (1, m), (2, uc)] hp jh) = some (.returned rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric (hlStepHooksOf sub)
      ⟨pc, uc :: m :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "computeNextGeneration-ZIaKswc"
      "(Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Z)J" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCallH sub HashLifeAlgorithm_computeNextGeneration_handlers (fun _ _ => none)
      120 HashLifeAlgorithm_computeNextGeneration_prog
      (hlStepInitState [(0, self), (1, m), (2, uc)] hp jh) with
    | some (.returned rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | _ => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCallH_eq, hrun]

private theorem hls_call_computeNextGen_l4_default {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self m uc mask marker rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 25 HashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
      (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, marker :: mask :: uc :: m :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "computeNextGeneration-ZIaKswc$default"
      "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;ZILjava/lang/Object;)J" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 25 HashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
      (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_computeNextGen_cell {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self m uc rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmResWithHandlers sub HashLifeAlgorithm_computeNextGeneration_1_handlers (fun _ _ => none)
      960 HashLifeAlgorithm_computeNextGeneration_1_prog
      (hlStepInitState [(0, self), (1, m), (2, uc)] hp jh) = some (.returned rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric (hlStepHooksOf sub)
      ⟨pc, uc :: m :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "computeNextGeneration"
      "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Z)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCallH sub HashLifeAlgorithm_computeNextGeneration_1_handlers (fun _ _ => none)
      960 HashLifeAlgorithm_computeNextGeneration_1_prog
      (hlStepInitState [(0, self), (1, m), (2, uc)] hp jh) with
    | some (.returned rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | _ => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCallH_eq, hrun]

private theorem hls_call_computeNextGen_cell_default {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self m uc mask marker rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 25 HashLifeAlgorithm_computeNextGeneration_default_prog
      (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, marker :: mask :: uc :: m :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "computeNextGeneration$default"
      "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 25 HashLifeAlgorithm_computeNextGeneration_default_prog
      (hlStepInitState [(0, self), (1, m), (2, uc), (3, mask), (4, marker)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_access_computeNextGenMemoized {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self leaf rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 15 HashLifeAlgorithm_access_computeNextGenerationMemoized_prog
      (hlStepInitState [(0, self), (1, leaf)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, leaf :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "access$computeNextGenerationMemoized-VKZWuLQ"
      "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;J)I" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 15 HashLifeAlgorithm_access_computeNextGenerationMemoized_prog
      (hlStepInitState [(0, self), (1, leaf)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_computeNextGenMemoized {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self leaf rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 15 HashLifeAlgorithm_computeNextGenerationMemoized_prog
      (hlStepInitState [(0, self), (1, leaf)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric (hlStepHooksOf sub)
      ⟨pc, leaf :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "computeNextGenerationMemoized-VKZWuLQ" "(J)I" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 15 HashLifeAlgorithm_computeNextGenerationMemoized_prog
      (hlStepInitState [(0, self), (1, leaf)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_computeNextGenImpl {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self cs rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 200 HashLifeAlgorithm_computeNextGenerationImpl_prog
      (hlStepInitState [(0, self), (1, cs)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric (hlStepHooksOf sub)
      ⟨pc, cs :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "computeNextGenerationImpl"
      "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 200 HashLifeAlgorithm_computeNextGenerationImpl_prog
      (hlStepInitState [(0, self), (1, cs)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_access_computeNextGenImpl {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self cs rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 15 HashLifeAlgorithm_access_computeNextGenerationImpl_prog
      (hlStepInitState [(0, self), (1, cs)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, cs :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "access$computeNextGenerationImpl"
      "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 15 HashLifeAlgorithm_access_computeNextGenerationImpl_prog
      (hlStepInitState [(0, self), (1, cs)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_computeLevel4NextGen {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap}
    {s1 s2 s3 s4 : HlStepState} {hh : UInt32} {nw ne sw se : UInt64} {fnVal : HlStepVal}
    {rNw rNe rSw rSe : UInt32} {rest : List HlStepVal}
    (h1 : Jvm.runJvmRes sub 20 HashLifeAlgorithm_computeNextGeneration_1_1_invoke_prog
      (hlStepInitState [(0, fnVal), (1, .i64 (packLeafNodeModel
        (centeredSubnodeLevel3Model nw) (centeredHorizontalSubnodeLevel3Model nw ne)
        (centeredVerticalSubnodeLevel3Model nw sw) (centeredSubSubnodeLevel4Model nw ne sw se)))]
        hp jh) = some (.boxedInt rNw, s1))
    (h2 : Jvm.runJvmRes sub 20 HashLifeAlgorithm_computeNextGeneration_1_1_invoke_prog
      (hlStepInitState [(0, fnVal), (1, .i64 (packLeafNodeModel
        (centeredHorizontalSubnodeLevel3Model nw ne) (centeredSubnodeLevel3Model ne)
        (centeredSubSubnodeLevel4Model nw ne sw se) (centeredVerticalSubnodeLevel3Model ne se)))]
        s1.heap s1.jvmHeap) = some (.boxedInt rNe, s2))
    (h3 : Jvm.runJvmRes sub 20 HashLifeAlgorithm_computeNextGeneration_1_1_invoke_prog
      (hlStepInitState [(0, fnVal), (1, .i64 (packLeafNodeModel
        (centeredVerticalSubnodeLevel3Model nw sw) (centeredSubSubnodeLevel4Model nw ne sw se)
        (centeredSubnodeLevel3Model sw) (centeredHorizontalSubnodeLevel3Model sw se)))]
        s2.heap s2.jvmHeap) = some (.boxedInt rSw, s3))
    (h4 : Jvm.runJvmRes sub 20 HashLifeAlgorithm_computeNextGeneration_1_1_invoke_prog
      (hlStepInitState [(0, fnVal), (1, .i64 (packLeafNodeModel
        (centeredSubSubnodeLevel4Model nw ne sw se) (centeredVerticalSubnodeLevel3Model ne se)
        (centeredHorizontalSubnodeLevel3Model sw se) (centeredSubnodeLevel3Model se)))]
        s3.heap s3.jvmHeap) = some (.boxedInt rSe, s4)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, fnVal :: .ext (.macroCell (.level4Node hh nw ne sw se)) :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeComputationKt" "computeLevel4NextGeneration"
      "(Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Lkotlin/jvm/functions/Function1;)J" =
    .inl (some ⟨pc + 1, .i64 (packLeafNodeModel rNw rNe rSw rSe) :: rest, locs, s4.jvmHeap, s4.heap⟩) := by
  let callLeaf (leaf : UInt64) (cur : HlStepState) : Option (UInt32 × HlStepState) :=
    match hlsCall sub 20 HashLifeAlgorithm_computeNextGeneration_1_1_invoke_prog
        (hlStepInitState [(0, fnVal), (1, .i64 leaf)] cur.heap cur.jvmHeap) with
    | some (.boxedInt r, s') => some (r, { cur with heap := s'.heap, jvmHeap := s'.jvmHeap })
    | _ => none
  change ((match callLeaf (packLeafNodeModel (centeredSubnodeLevel3Model nw) (centeredHorizontalSubnodeLevel3Model nw ne)
        (centeredVerticalSubnodeLevel3Model nw sw) (centeredSubSubnodeLevel4Model nw ne sw se))
        ⟨pc, fnVal :: .ext (.macroCell (.level4Node hh nw ne sw se)) :: rest, locs, jh, hp⟩ with
    | none => .inr none
    | some (rNw, s1) =>
      match callLeaf (packLeafNodeModel (centeredHorizontalSubnodeLevel3Model nw ne) (centeredSubnodeLevel3Model ne)
          (centeredSubSubnodeLevel4Model nw ne sw se) (centeredVerticalSubnodeLevel3Model ne se)) s1 with
      | none => .inr none
      | some (rNe, s2) =>
        match callLeaf (packLeafNodeModel (centeredVerticalSubnodeLevel3Model nw sw) (centeredSubSubnodeLevel4Model nw ne sw se)
            (centeredSubnodeLevel3Model sw) (centeredHorizontalSubnodeLevel3Model sw se)) s2 with
        | none => .inr none
        | some (rSw, s3) =>
          match callLeaf (packLeafNodeModel (centeredSubSubnodeLevel4Model nw ne sw se) (centeredVerticalSubnodeLevel3Model ne se)
              (centeredHorizontalSubnodeLevel3Model sw se) (centeredSubnodeLevel3Model se)) s3 with
          | none => .inr none
          | some (rSe, s4) =>
            .inl (some ⟨pc + 1, .i64 (packLeafNodeModel rNw rNe rSw rSe) :: rest, locs, s4.jvmHeap, s4.heap⟩)) :
    Sum (Option HlStepState) (Option HlStepVal)) = _
  dsimp only [callLeaf]
  rw [hlsCall_eq, h1]; dsimp only
  rw [h2]; dsimp only
  rw [h3]; dsimp only
  rw [h4]

private theorem hls_call_access_centeredSubnode {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {mc rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 15 HashLifeAlgorithmKt_access_centeredSubnode_prog
      (hlStepInitState [(0, mc)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, mc :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithmKt" "access$centeredSubnode"
      "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 15 HashLifeAlgorithmKt_access_centeredSubnode_prog
      (hlStepInitState [(0, mc)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_access_centeredHorizontal {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {w e rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 15 HashLifeAlgorithmKt_access_centeredHorizontalSubnode_prog
      (hlStepInitState [(0, w), (1, e)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, e :: w :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithmKt" "access$centeredHorizontalSubnode"
      "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 15 HashLifeAlgorithmKt_access_centeredHorizontalSubnode_prog
      (hlStepInitState [(0, w), (1, e)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_access_centeredVertical {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {n s rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 15 HashLifeAlgorithmKt_access_centeredVerticalSubnode_prog
      (hlStepInitState [(0, n), (1, s)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, s :: n :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithmKt" "access$centeredVerticalSubnode"
      "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 15 HashLifeAlgorithmKt_access_centeredVerticalSubnode_prog
      (hlStepInitState [(0, n), (1, s)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_hlcs_getOffset {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap}
    {addr : Nat} {v : HlStepVal} {rest : List HlStepVal}
    (hread : jh.readField? (.heapRef addr) "offset" = some v) :
    Jvm.stepInvokeVirtualGeneric (hlStepHooksOf sub)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/model/HashLifeCellState" "getOffset-nOcc-ac" "()J" =
    .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) := by
  change ((match jh.readField? (.heapRef addr) "offset" with
    | some v => .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hread]

private theorem hls_call_hlcs_getMacroCell {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap}
    {addr : Nat} {v : HlStepVal} {rest : List HlStepVal}
    (hread : jh.readField? (.heapRef addr) "macroCell" = some v) :
    Jvm.stepInvokeVirtualGeneric (hlStepHooksOf sub)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/model/HashLifeCellState" "getMacroCell" "()Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) := by
  change ((match jh.readField? (.heapRef addr) "macroCell" with
    | some v => .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hread]

private theorem hls_call_expandCentered {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap}
    {addr : Nat} {off : UInt64} {m : Algorithm.MacroCell} {rest : List HlStepVal}
    (hoff : jh.readField? (.heapRef addr) "offset" = some (.i64 off))
    (hmc : jh.readField? (.heapRef addr) "macroCell" = some (.ext (.macroCell m))) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/model/HashLifeCellStateKt" "expandCentered"
      "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
    .inl (some ⟨pc + 1,
      .heapRef (jh.allocFast (.instance "com/alexvanyo/composelife/model/HashLifeCellState"
        [("offset", .i64 (hlsIntOffsetPlus off (hlsPackCoord32 (Algorithm.expandOffsetDeltaUInt m.level) (Algorithm.expandOffsetDeltaUInt m.level)))),
         ("macroCell", .ext (.macroCell (Algorithm.expandCentered m)))])).1 :: rest,
      locs,
      (jh.allocFast (.instance "com/alexvanyo/composelife/model/HashLifeCellState"
        [("offset", .i64 (hlsIntOffsetPlus off (hlsPackCoord32 (Algorithm.expandOffsetDeltaUInt m.level) (Algorithm.expandOffsetDeltaUInt m.level)))),
         ("macroCell", .ext (.macroCell (Algorithm.expandCentered m)))])).2,
      hp⟩) := by
  change ((match jh.readField? (.heapRef addr) "offset", jh.readField? (.heapRef addr) "macroCell" with
    | some (.i64 off), some (.ext (.macroCell m)) =>
      let delta := Algorithm.expandOffsetDeltaUInt m.level
      let newOff := hlsIntOffsetPlus off (hlsPackCoord32 delta delta)
      let newMc := Algorithm.expandCentered m
      let (addr', h') := jh.allocFast (.instance "com/alexvanyo/composelife/model/HashLifeCellState"
        [("offset", .i64 newOff), ("macroCell", .ext (.macroCell newMc))])
      .inl (some ⟨pc + 1, .heapRef addr' :: rest, locs, h', hp⟩)
    | _, _ => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hoff, hmc]

private theorem hls_call_access_getLevel4NodeMap_p {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 10 HashLifeAlgorithm_access_getLevel4NodeMap_p_prog
      (hlStepInitState [(0, self)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "access$getLevel4NodeMap$p"
      "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/ObjectLongCache;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 10 HashLifeAlgorithm_access_getLevel4NodeMap_p_prog
      (hlStepInitState [(0, self)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_access_getCellNodeMap_p {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 10 HashLifeAlgorithm_access_getCellNodeMap_p_prog
      (hlStepInitState [(0, self)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "access$getCellNodeMap$p"
      "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/Cache;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 10 HashLifeAlgorithm_access_getCellNodeMap_p_prog
      (hlStepInitState [(0, self)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_computeNextGen_1_1_init {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {self outer : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 15 HashLifeAlgorithm_computeNextGeneration_1_1_init_prog
      (hlStepInitState [(0, self), (1, outer)] hp jh) = some (.unit, endSt)) :
    Jvm.stepInvokeSpecialGeneric (hlStepHooksOf sub)
      ⟨pc, outer :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeNextGeneration$1$1" "<init>"
      "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)V" =
    .inl (some ⟨pc + 1, rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 15 HashLifeAlgorithm_computeNextGeneration_1_1_init_prog
      (hlStepInitState [(0, self), (1, outer)] hp jh) with
    | some (.unit, endSt) => .inl (some ⟨pc + 1, rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | _ => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_centeredSubnode_1 {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {mc rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 90 HashLifeAlgorithmKt_centeredSubnode_1_prog
      (hlStepInitState [(0, mc)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, mc :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithmKt" "centeredSubnode"
      "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 90 HashLifeAlgorithmKt_centeredSubnode_1_prog
      (hlStepInitState [(0, mc)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_centeredHorizontal_1 {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {w e rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 90 HashLifeAlgorithmKt_centeredHorizontalSubnode_1_prog
      (hlStepInitState [(0, w), (1, e)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, e :: w :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithmKt" "centeredHorizontalSubnode"
      "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 90 HashLifeAlgorithmKt_centeredHorizontalSubnode_1_prog
      (hlStepInitState [(0, w), (1, e)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_centeredVertical_1 {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {n s rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 90 HashLifeAlgorithmKt_centeredVerticalSubnode_1_prog
      (hlStepInitState [(0, n), (1, s)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, s :: n :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithmKt" "centeredVerticalSubnode"
      "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 90 HashLifeAlgorithmKt_centeredVerticalSubnode_1_prog
      (hlStepInitState [(0, n), (1, s)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_centeredSubSubnode {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {mc rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 25 HashLifeAlgorithmKt_centeredSubSubnode_prog
      (hlStepInitState [(0, mc)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, mc :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithmKt" "centeredSubSubnode"
      "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 25 HashLifeAlgorithmKt_centeredSubSubnode_prog
      (hlStepInitState [(0, mc)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_call_access_centeredSubSubnode {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap} {endSt : HlStepState}
    {mc rv : HlStepVal} {rest : List HlStepVal}
    (hrun : Jvm.runJvmRes sub 15 HashLifeAlgorithmKt_access_centeredSubSubnode_prog
      (hlStepInitState [(0, mc)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (hlStepHooksOf sub)
      ⟨pc, mc :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithmKt" "access$centeredSubSubnode"
      "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match hlsCall sub 15 HashLifeAlgorithmKt_access_centeredSubSubnode_prog
      (hlStepInitState [(0, mc)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option HlStepState) (Option HlStepVal)) = _
  rw [hlsCall_eq, hrun]

private theorem hls_get_push (objs : Array (Jvm.HeapObj HlStepExt)) (obj : Jvm.HeapObj HlStepExt) :
    (⟨objs.push obj, []⟩ : Jvm.JvmHeap HlStepExt).get? objs.size = some obj := by
  unfold Jvm.JvmHeap.get?
  dsimp only
  simp

private theorem hls_readField_push (objs : Array (Jvm.HeapObj HlStepExt)) (cls : String)
    (fields : List (String × HlStepVal)) (fld : String) (v : HlStepVal)
    (hf : (fields.find? (fun p => p.1 == fld)).map Prod.snd = some v) :
    (⟨objs.push (.instance cls fields), []⟩ : Jvm.JvmHeap HlStepExt).readField? (.heapRef objs.size) fld = some v := by
  unfold Jvm.JvmHeap.readField?
  dsimp only
  have hlen : objs.toList.length = objs.size := rfl
  have h1 : (objs.push (.instance cls fields)).toList[objs.size]? = some (.instance cls fields) := by
    simp [Array.toList_push, hlen]
  rw [h1]; exact hf

private theorem hls_setFast_push (objs : Array (Jvm.HeapObj HlStepExt)) (obj1 obj2 : Jvm.HeapObj HlStepExt) :
    (⟨objs.push obj1, []⟩ : Jvm.JvmHeap HlStepExt).setFast objs.size obj2 = ⟨objs.push obj2, []⟩ := by
  unfold Jvm.JvmHeap.setFast
  dsimp only
  congr 1
  apply Array.ext'
  have hlen : objs.toList.length = objs.size := rfl
  simp [Array.toList_push, hlen]

private theorem hls_allocFast_eq (objs : Array (Jvm.HeapObj HlStepExt)) (obj : Jvm.HeapObj HlStepExt) :
    (⟨objs, []⟩ : Jvm.JvmHeap HlStepExt).allocFast obj = (objs.size, ⟨objs.push obj, []⟩) := by
  unfold Jvm.JvmHeap.allocFast
  cases objs
  simp [Array.size, Array.push, List.concat_eq_append]

private theorem hls_heapExtends_push (objs : Array (Jvm.HeapObj HlStepExt)) (obj : Jvm.HeapObj HlStepExt) :
    HlHeapExtends ⟨objs, []⟩ ⟨objs.push obj, []⟩ := by
  have h := hls_heapExtends_allocFast ⟨objs, []⟩ obj
  rw [hls_allocFast_eq] at h
  exact h

private theorem hls_updateField_push (cls fld : String) (v : HlStepVal) :
    ∀ (l : List (Jvm.HeapObj HlStepExt)),
      Jvm.updateInstanceFieldInList hlsIsSubtypeOf cls fld v (l ++ [.instance cls []]) l.length =
        .updated (l ++ [.instance cls [(fld, v)]])
  | [] => by simp [Jvm.updateInstanceFieldInList]
  | o :: os => by
    simp only [List.cons_append, List.length_cons, Jvm.updateInstanceFieldInList]
    rw [hls_updateField_push cls fld v os]

private theorem hls_runFast_step_nonbranch {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {pc : Nat} {instr : Jvm.JvmInstr} {rest : List Jvm.JvmInstr}
    {stk stk' : List (Jvm.JvmVal Ext)} {locs locs' : Nat → Jvm.JvmVal Ext}
    {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap}
    (hbr : Jvm.isBranchInstr instr = false)
    (hnoI2l : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r'))
    (hstep : Jvm.stepInstr hooks instr ⟨pc, stk, locs, jh, hp⟩ = .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (instr :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch hooks fuel prog pc instr rest ⟨pc, stk, locs, jh, hp⟩ hbr hnoI2l]
  rw [hstep]; simp

private theorem hls_arr_len_eq (objs : Array (Jvm.HeapObj HlStepExt)) :
    objs.toList.length = objs.size := rfl

private theorem hls_arr_push_eq (objs : Array (Jvm.HeapObj HlStepExt)) (o : Jvm.HeapObj HlStepExt) :
    Array.mk (objs.toList ++ [o]) = objs.push o := by
  cases objs; simp [Array.push, List.concat_eq_append]

private theorem hls_runFast_goto {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {pc tgt : Nat} {rest : List Jvm.JvmInstr} {stk : List (Jvm.JvmVal Ext)}
    {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap} :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.goto tgt :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks fuel prog tgt (prog.drop tgt) ⟨tgt, stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_goto hooks

private theorem hls_runFastH_if_icmpne_taken {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {handlers : List Jvm.JvmExceptionHandler}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {pc tgt : Nat} {rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext}
    {jh : Jvm.JvmHeap Ext} {hp : Heap} (hne : (a == b) = false) :
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) (fuel + 1) prog pc
      (.if_icmpne tgt :: rest) ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) fuel prog tgt
      (prog.drop tgt) ⟨tgt, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResWithHandlersFast.eq_def]
  simp only [Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, hne,
    Bool.not_false, ↓reduceIte]

private theorem hls_step_putfield_fresh {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {objs : Array (Jvm.HeapObj HlStepExt)} {hp : HlStepHeap}
    {cls fld desc : String} {v : HlStepVal} {rest : List HlStepVal}
    (hnarrow : Jvm.narrowForFieldDesc desc v = v) :
    Jvm.stepInstr (hlStepHooksOf sub) (.putfield cls fld desc)
      ⟨pc, v :: .heapRef objs.size :: rest, locs, ⟨objs.push (.instance cls []), []⟩, hp⟩ =
    .inl (some ⟨pc + 1, rest, locs, ⟨objs.push (.instance cls [(fld, v)]), []⟩, hp⟩) := by
  cases objs with | mk l =>
  dsimp only [Jvm.stepInstr, hlStepHooksOf, Array.push, Array.size]
  rw [List.concat_eq_append, hnarrow, hls_updateField_push]
  simp only [List.concat_eq_append]

private theorem hls_step_object_init_heap {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap}
    {addr : Nat} {cls : String} {fields : List (String × HlStepVal)} {rest : List HlStepVal}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInvokeSpecialGeneric (hlStepHooksOf sub)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ "java/lang/Object" "<init>" "()V" =
    .inl (some ⟨pc + 1, rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInvokeSpecialGeneric
  simp +decide only [hget]

private theorem hls_step_getfield_heap {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap}
    {addr : Nat} {cls fld desc : String} {fields : List (String × HlStepVal)}
    {v : HlStepVal} {rest : List HlStepVal}
    (hget : jh.get? addr = some (.instance cls fields))
    (hf : (fields.find? (fun p => p.1 == fld)).map Prod.snd = some v) :
    Jvm.stepInstr (hlStepHooksOf sub) (.getfield cls fld desc)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr
  dsimp only [hlStepHooksOf]
  rw [hget]
  simp [hf]

private theorem hls_step_checkcast_heap {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {pc : Nat}
    {locs : Nat → HlStepVal} {jh : Jvm.JvmHeap HlStepExt} {hp : HlStepHeap}
    {addr : Nat} {objCls supCls : String} {fields : List (String × HlStepVal)} {rest : List HlStepVal}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (objCls == supCls || hlsIsSubtypeOf objCls supCls) = true) :
    Jvm.stepInstr (hlStepHooksOf sub) (.checkcast supCls)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, .heapRef addr :: rest, locs, jh, hp⟩) := by
  have hsub' : (supCls = objCls ∨ supCls = "java/lang/Object") ∨ hlsIsSubtypeOf objCls supCls = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hsub
    rcases hsub with rfl | h
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr h
  unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf Jvm.HeapObj.matchesType
  dsimp only [hlStepHooksOf]
  rw [hget]
  simp [hsub']

private theorem hls_lcmp_pos_eq_one {a : UInt64} (hne : a ≠ 0) (hlt : a.toNat < 2 ^ 63) :
    (if (a == 0) = true then (0 : UInt32)
      else if a.toBitVec.slt (UInt64.toBitVec 0) = true then 4294967295 else 1) = 1 := by
  have hbeq : (a == 0) = false := beq_false_of_ne hne
  have hslt : a.toBitVec.slt (UInt64.toBitVec 0) = false := by
    rw [BitVec.slt_eq_decide]
    simp only [decide_eq_false_iff_not, BitVec.toInt_eq_msb_cond]
    have hmsb : a.toBitVec.msb = false := by
      rw [BitVec.msb_eq_decide]
      simp only [decide_eq_false_iff_not]
      change ¬ (2 ^ 63 ≤ a.toNat)
      omega
    rw [hmsb]; simp
  rw [hbeq, hslt]; rfl

local macro "hls_norm" : tactic =>
  `(tactic| (try dsimp only [hlStepInitState, Jvm.initJvmState, List.foldl]
             try simp +decide only [Jvm.setLocal, hls_allocFast_eq, hls_arr_len_eq, hls_arr_push_eq, ↓reduceIte]))

local macro "hls_step" : tactic =>
  `(tactic| (jvm_auto_step; try hls_norm))

/-! #### 3.1: Leaf, Level-4, and Canonicalization Soundness -/

theorem hlStep_computeNextGenerationMemoized_sound (recDepth : Nat) (hrec : 2 ≤ recDepth)
    (w : UInt64) (hp : HlStepHeap) (hsound : hp.caches.Sound) (jh : Jvm.JvmHeap HlStepExt) :
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooks recDepth) 15 HashLifeAlgorithm_computeNextGenerationMemoized_prog
        (hlStepInitState [(0, .ext .algo), (1, .i64 w)] hp jh) =
        some (.i32 (Algorithm.computeLeafNextGen8x8BranchUInt w), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 2 := ⟨recDepth - 2, by omega⟩
  change ∃ endSt, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 1))) 15 _ _ = _ ∧ _ ∧ _
  cases hlook : hlsAssocLookup hp.caches.leafStep w with
  | some v =>
    have hv := hls_assocLookup_sound hsound.leafStep hlook
    subst hv
    generalize hlStepHooks (r + 1) = sub
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · hls_norm; jvm_to_fast; hls_step
      rw [hls_runFast_invokevirtual (hls_cache_leafStep_hit hlook)]
      hls_step
    · exact hsound
    · rfl
  | none =>
    have hleaf := hls_leaf_model_eq w
    have hlam : ∃ s', Jvm.runJvmRes (hlStepHooks (r + 1)) 20 HashLifeAlgorithm_leafNodeMap_lambda_0_prog
        (hlStepInitState [(0, .boxedULong w)] hp jh) =
        some (.i32 (Algorithm.computeLeafNextGen8x8BranchUInt w), s') ∧
        s'.heap = hp ∧ s'.jvmHeap = jh := by
      rw [← hleaf]
      change ∃ s', Jvm.runJvmRes (hlStepHooksOf (hlStepHooks r)) 20 _ _ = _ ∧ _ ∧ _
      generalize hlStepHooks r = sub0
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · hls_norm; jvm_to_fast; hls_step
      · rfl
      · rfl
    obtain ⟨s', hlamEq, hlamHp, hlamJh⟩ := hlam
    generalize hlStepHooks (r + 1) = sub at hlamEq ⊢
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · hls_norm; jvm_to_fast; hls_step
      rw [hls_runFast_invokevirtual (hls_cache_leafStep_miss hlook hlamEq)]
      hls_step
    · simp only [hlamHp]
      exact ⟨hsound.canonCell, hsound.canonL4, hsound.cellStep, hsound.l4Step, fun p hp'' => by
        rcases List.mem_cons.mp hp'' with rfl | hmem
        · rfl
        · exact hsound.leafStep p hmem⟩
    · exact hlamJh

private theorem hlStep_makeCanonical_1_false_sound (sub : Jvm.JvmHooks HlStepExt HlStepHeap)
    (nw ne sw se : UInt64) (hh : UInt32) (hp : HlStepHeap) (jh : Jvm.JvmHeap HlStepExt) :
    let m := Algorithm.MacroCell.level4Node hh nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooksOf sub) 20 HashLifeAlgorithm_makeCanonical_1_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)), (2, .i32 0)] hp jh) =
        some (.ext (.macroCell m), endSt) ∧
      endSt.heap = hp ∧
      endSt.jvmHeap = jh := by
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
  · rfl
  · rfl

theorem hlStep_makeCanonical_1_sound (recDepth : Nat) (hrec : 3 ≤ recDepth)
    (nw ne sw se : UInt64) (hh : UInt32) (useCache : Bool)
    (hp : HlStepHeap) (hsound : hp.caches.Sound) (jh : Jvm.JvmHeap HlStepExt) :
    let m := Algorithm.MacroCell.level4Node hh nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooks recDepth) 20 HashLifeAlgorithm_makeCanonical_1_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)),
          (2, .i32 (if useCache then 1 else 0))] hp jh) =
        some (.ext (.macroCell m), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 3 := ⟨recDepth - 3, by omega⟩
  dsimp only
  cases useCache with
  | false =>
    obtain ⟨endSt, h1, h2, h3⟩ := hlStep_makeCanonical_1_false_sound (hlStepHooks (r + 2)) nw ne sw se hh hp jh
    exact ⟨endSt, h1, h2 ▸ hsound, h3⟩
  | true =>
    change ∃ endSt, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 2))) 20 _ _ = _ ∧ _ ∧ _
    cases hlook : hlsAssocLookup hp.caches.canonL4 (.level4Node hh nw ne sw se) with
    | some v =>
      have hv : v = .level4Node hh nw ne sw se := hls_assocLookup_sound (f := id) hsound.canonL4 hlook
      subst hv
      generalize hlStepHooks (r + 2) = sub
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · hls_norm; jvm_to_fast; hls_step
        rw [hls_runFast_invokevirtual (hls_cache_canonL4_hit hlook)]
        hls_step
      · exact hsound
      · rfl
    | none =>
      obtain ⟨s0, h0, h0Hp, h0Jh⟩ := hlStep_makeCanonical_1_false_sound (hlStepHooks r) nw ne sw se hh hp jh
      have hlam : ∃ s', Jvm.runJvmRes (hlStepHooks (r + 2)) 30 HashLifeAlgorithm_canonicalLevel4NodeMap_lambda_0_prog
          (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell (.level4Node hh nw ne sw se)))] hp jh) =
          some (.ext (.macroCell (.level4Node hh nw ne sw se)), s') ∧
          s'.heap = hp ∧ s'.jvmHeap = jh := by
        change ∃ s', Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 1))) 30 _ _ = _ ∧ _ ∧ _
        change Jvm.runJvmRes (hlStepHooks (r + 1)) 20 _ _ = _ at h0
        generalize hlStepHooks (r + 1) = sub1 at h0 ⊢
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · hls_norm; jvm_to_fast; hls_step
          rw [hls_runFast_invokespecial (hls_call_makeCanonical_1 h0)]
          hls_step
        · exact h0Hp
        · exact h0Jh
      obtain ⟨s', hlamEq, hlamHp, hlamJh⟩ := hlam
      generalize hlStepHooks (r + 2) = sub2 at hlamEq ⊢
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · hls_norm; jvm_to_fast; hls_step
        rw [hls_runFast_invokevirtual (hls_cache_canonL4_miss hlook hlamEq)]
        hls_step
      · simp only [hlamHp]
        exact ⟨hsound.canonCell, fun p hp'' => by
          rcases List.mem_cons.mp hp'' with rfl | hmem
          · rfl
          · exact hsound.canonL4 p hmem,
          hsound.cellStep, hsound.l4Step, hsound.leafStep⟩
      · exact hlamJh

/-! #### 3.2: `makeCanonical` Full Mutual Inductive Soundness (Depth 4..30) -/

private theorem hlStep_makeCanonical_default_1_sound (recDepth : Nat) (hrec : 4 ≤ recDepth)
    (nw ne sw se : UInt64) (hh : UInt32) (hp : HlStepHeap) (hsound : hp.caches.Sound) (jh : Jvm.JvmHeap HlStepExt) :
    let m := Algorithm.MacroCell.level4Node hh nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooks recDepth) 25 HashLifeAlgorithm_makeCanonical_default_1_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)), (2, .i32 0), (3, .i32 1), (4, .null)] hp jh) =
        some (.ext (.macroCell m), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 4 := ⟨recDepth - 4, by omega⟩
  obtain ⟨s1, hrun1, hS1, hJ1⟩ := hlStep_makeCanonical_1_sound (r + 3) (by omega) nw ne sw se hh true hp hsound jh
  simp only [↓reduceIte] at hrun1
  change ∃ endSt, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 3))) 25 _ _ = _ ∧ _ ∧ _
  generalize hlStepHooks (r + 3) = sub at hrun1 ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
    rw [hls_runFast_invokespecial (hls_call_makeCanonical_1 hrun1)]
    hls_step
  · exact hS1
  · exact hJ1

/-- One-shot helper for `makeCanonical_2_prog` (`size = 0`, `canonCell` miss, `useCache = false`). -/
private theorem hlStep_makeCanonical_2_empty_nocache {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {hh : UInt32}
    {nw ne sw se : Algorithm.MacroCell} {hp : HlStepHeap} {objs : Array (Jvm.HeapObj HlStepExt)}
    {s1 : HlStepState}
    (hlook : hlsAssocLookup hp.caches.canonCell (.cellNode hh nw ne sw se) = none)
    (hsz0 : (Algorithm.MacroCell.cellNode hh nw ne sw se).size = 0)
    (heqChildren : Algorithm.makeCellNode nw nw nw nw = .cellNode hh nw ne sw se)
    (hrun1 : Jvm.runJvmRes sub 25 HashLifeAlgorithm_makeCanonical_default_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell nw)), (2, .i32 0), (3, .i32 1), (4, .null)] hp ⟨objs, []⟩) =
      some (.ext (.macroCell nw), s1))
    (hJ1 : s1.jvmHeap = ⟨objs, []⟩) :
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooksOf sub) 110 HashLifeAlgorithm_makeCanonical_2_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell (.cellNode hh nw ne sw se))), (2, .i32 0)] hp ⟨objs, []⟩) =
        some (.ext (.macroCell (.cellNode hh nw ne sw se)), endSt) ∧
      endSt.heap = s1.heap ∧ endSt.jvmHeap = ⟨objs, []⟩ := by
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
    rw [hlook]; hls_step
    rw [hsz0]; hls_step
    rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun1), hJ1]
    hls_step
    rw [heqChildren]
  · rfl
  · rfl

/-- One-shot helper for `makeCanonical_2_prog` (`size = 0`, `canonCell` miss, `useCache = true`). -/
private theorem hlStep_makeCanonical_2_empty_cached {sub0 : Jvm.JvmHooks HlStepExt HlStepHeap} {hh : UInt32}
    {nw ne sw se : Algorithm.MacroCell} {hp : HlStepHeap} {objs : Array (Jvm.HeapObj HlStepExt)}
    {s1 : HlStepState}
    (hlook : hlsAssocLookup hp.caches.canonCell (.cellNode hh nw ne sw se) = none)
    (hsz0 : (Algorithm.MacroCell.cellNode hh nw ne sw se).size = 0)
    (heqChildren : Algorithm.makeCellNode nw nw nw nw = .cellNode hh nw ne sw se)
    (hrun1 : Jvm.runJvmRes (hlStepHooksOf (hlStepHooksOf sub0)) 25 HashLifeAlgorithm_makeCanonical_default_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell nw)), (2, .i32 0), (3, .i32 1), (4, .null)] hp ⟨objs, []⟩) =
      some (.ext (.macroCell nw), s1))
    (hS1 : s1.heap.caches.Sound) (hJ1 : s1.jvmHeap = ⟨objs, []⟩)
    (hsub : ∀ (hp2 : HlStepHeap), hp2.caches.Sound →
      ∃ s2, Jvm.runJvmRes sub0 25 HashLifeAlgorithm_makeCanonical_default_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell nw)), (2, .i32 0), (3, .i32 1), (4, .null)] hp2 ⟨objs, []⟩) =
        some (.ext (.macroCell nw), s2) ∧ s2.heap.caches.Sound ∧ s2.jvmHeap = ⟨objs, []⟩) :
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooksOf (hlStepHooksOf (hlStepHooksOf sub0))) 110 HashLifeAlgorithm_makeCanonical_2_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell (.cellNode hh nw ne sw se))), (2, .i32 1)] hp ⟨objs, []⟩) =
        some (.ext (.macroCell (.cellNode hh nw ne sw se)), endSt) ∧
      endSt.heap.caches.Sound ∧ endSt.jvmHeap = ⟨objs, []⟩ := by
  cases hlook1 : hlsAssocLookup s1.heap.caches.canonCell (.cellNode hh nw ne sw se) with
  | some v =>
    have hv : v = .cellNode hh nw ne sw se := hls_assocLookup_sound (f := id) hS1.canonCell hlook1
    subst hv
    generalize hlStepHooksOf (hlStepHooksOf sub0) = sub2 at hrun1 ⊢
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · hls_norm; jvm_to_fast; hls_step
      rw [hlook]; hls_step
      rw [hsz0]; hls_step
      rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun1), hJ1]
      hls_step
      rw [heqChildren]; hls_step
      rw [hls_runFast_invokevirtual (hls_cache_canonCell_hit hlook1)]
      hls_step
    · exact hS1
    · rfl
  | none =>
    obtain ⟨s2, hrun2, hS2, hJ2⟩ := hsub s1.heap hS1
    obtain ⟨si, hsiEq, hsiHp, hsiJh⟩ :=
      hlStep_makeCanonical_2_empty_nocache hlook1 hsz0 heqChildren hrun2 hJ2
    have hlam : ∃ sl,
        Jvm.runJvmRes (hlStepHooksOf (hlStepHooksOf sub0)) 120 HashLifeAlgorithm_canonicalCellNodeMap_lambda_0_prog
          (hlStepInitState [(0, .ext .algo), (1, .ext (.wrapper (.cellNode hh nw ne sw se)))] s1.heap ⟨objs, []⟩) =
          some (.ext (.macroCell (.cellNode hh nw ne sw se)), sl) ∧
        sl.heap = si.heap ∧ sl.jvmHeap = ⟨objs, []⟩ := by
      generalize hlStepHooksOf sub0 = sub1 at hsiEq ⊢
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · hls_norm; jvm_to_fast; hls_step
        rw [hls_runFast_invokespecial (hls_call_makeCanonical_2 hsiEq), hsiJh]
        hls_step
      · rfl
      · rfl
    obtain ⟨sl, hslEq, hslHp, hslJh⟩ := hlam
    generalize hlStepHooksOf (hlStepHooksOf sub0) = sub2 at hrun1 hslEq ⊢
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · hls_norm; jvm_to_fast; hls_step
      rw [hlook]; hls_step
      rw [hsz0]; hls_step
      rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun1), hJ1]
      hls_step
      rw [heqChildren]; hls_step
      rw [hls_runFast_invokevirtual (hls_cache_canonCell_miss hlook1 hslEq)]
      hls_step
    · simp only [hslHp, hsiHp]
      exact ⟨fun p hp'' => by
        rcases List.mem_cons.mp hp'' with rfl | hmem
        · rfl
        · exact hS2.canonCell p hmem,
        hS2.canonL4, hS2.cellStep, hS2.l4Step, hS2.leafStep⟩
    · exact hslJh

/-- One-shot helper for `makeCanonical_2_prog` (`size ≠ 0`, `canonCell` miss, `useCache = false`). -/
private theorem hlStep_makeCanonical_2_nonempty_nocache {sub : Jvm.JvmHooks HlStepExt HlStepHeap} {hh : UInt32}
    {nw ne sw se : Algorithm.MacroCell} {hp : HlStepHeap} {objs : Array (Jvm.HeapObj HlStepExt)}
    {s1 s2 s3 s4 : HlStepState}
    (hlook : hlsAssocLookup hp.caches.canonCell (.cellNode hh nw ne sw se) = none)
    (hcmp : (if ((Algorithm.MacroCell.cellNode hh nw ne sw se).size == 0) = true then (0 : UInt32)
        else if (Algorithm.MacroCell.cellNode hh nw ne sw se).size.toBitVec.slt (UInt64.toBitVec 0) = true
        then 4294967295 else 1) = 1)
    (hmake : Algorithm.MacroCell.cellNode hh nw ne sw se = Algorithm.makeCellNode nw ne sw se)
    (hrun1 : Jvm.runJvmRes sub 25 HashLifeAlgorithm_makeCanonical_default_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell nw)), (2, .i32 0), (3, .i32 1), (4, .null)] hp ⟨objs, []⟩) =
      some (.ext (.macroCell nw), s1))
    (hJ1 : s1.jvmHeap = ⟨objs, []⟩)
    (hrun2 : Jvm.runJvmRes sub 25 HashLifeAlgorithm_makeCanonical_default_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell ne)), (2, .i32 0), (3, .i32 1), (4, .null)] s1.heap ⟨objs, []⟩) =
      some (.ext (.macroCell ne), s2))
    (hJ2 : s2.jvmHeap = ⟨objs, []⟩)
    (hrun3 : Jvm.runJvmRes sub 25 HashLifeAlgorithm_makeCanonical_default_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell sw)), (2, .i32 0), (3, .i32 1), (4, .null)] s2.heap ⟨objs, []⟩) =
      some (.ext (.macroCell sw), s3))
    (hJ3 : s3.jvmHeap = ⟨objs, []⟩)
    (hrun4 : Jvm.runJvmRes sub 25 HashLifeAlgorithm_makeCanonical_default_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell se)), (2, .i32 0), (3, .i32 1), (4, .null)] s3.heap ⟨objs, []⟩) =
      some (.ext (.macroCell se), s4))
    (hJ4 : s4.jvmHeap = ⟨objs, []⟩) :
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooksOf sub) 110 HashLifeAlgorithm_makeCanonical_2_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell (.cellNode hh nw ne sw se))), (2, .i32 0)] hp ⟨objs, []⟩) =
        some (.ext (.macroCell (.cellNode hh nw ne sw se)), endSt) ∧
      endSt.heap = s4.heap ∧ endSt.jvmHeap = ⟨objs, []⟩ := by
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
    rw [hlook]; hls_step
    rw [hcmp]; hls_step
    rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun1), hJ1]
    hls_step
    rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun2), hJ2]
    hls_step
    rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun3), hJ3]
    hls_step
    rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun4), hJ4]
    hls_step
    rw [← hmake]
  · rfl
  · rfl

/-- One-shot helper for `makeCanonical_2_prog` (`size ≠ 0`, `canonCell` miss, `useCache = true`). -/
private theorem hlStep_makeCanonical_2_nonempty_cached {sub0 : Jvm.JvmHooks HlStepExt HlStepHeap} {hh : UInt32}
    {nw ne sw se : Algorithm.MacroCell} {hp : HlStepHeap} {objs : Array (Jvm.HeapObj HlStepExt)}
    {s1 s2 s3 s4 : HlStepState}
    (hlook : hlsAssocLookup hp.caches.canonCell (.cellNode hh nw ne sw se) = none)
    (hcmp : (if ((Algorithm.MacroCell.cellNode hh nw ne sw se).size == 0) = true then (0 : UInt32)
        else if (Algorithm.MacroCell.cellNode hh nw ne sw se).size.toBitVec.slt (UInt64.toBitVec 0) = true
        then 4294967295 else 1) = 1)
    (hmake : Algorithm.MacroCell.cellNode hh nw ne sw se = Algorithm.makeCellNode nw ne sw se)
    (hrun1 : Jvm.runJvmRes (hlStepHooksOf (hlStepHooksOf sub0)) 25 HashLifeAlgorithm_makeCanonical_default_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell nw)), (2, .i32 0), (3, .i32 1), (4, .null)] hp ⟨objs, []⟩) =
      some (.ext (.macroCell nw), s1))
    (hJ1 : s1.jvmHeap = ⟨objs, []⟩)
    (hrun2 : Jvm.runJvmRes (hlStepHooksOf (hlStepHooksOf sub0)) 25 HashLifeAlgorithm_makeCanonical_default_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell ne)), (2, .i32 0), (3, .i32 1), (4, .null)] s1.heap ⟨objs, []⟩) =
      some (.ext (.macroCell ne), s2))
    (hJ2 : s2.jvmHeap = ⟨objs, []⟩)
    (hrun3 : Jvm.runJvmRes (hlStepHooksOf (hlStepHooksOf sub0)) 25 HashLifeAlgorithm_makeCanonical_default_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell sw)), (2, .i32 0), (3, .i32 1), (4, .null)] s2.heap ⟨objs, []⟩) =
      some (.ext (.macroCell sw), s3))
    (hJ3 : s3.jvmHeap = ⟨objs, []⟩)
    (hrun4 : Jvm.runJvmRes (hlStepHooksOf (hlStepHooksOf sub0)) 25 HashLifeAlgorithm_makeCanonical_default_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell se)), (2, .i32 0), (3, .i32 1), (4, .null)] s3.heap ⟨objs, []⟩) =
      some (.ext (.macroCell se), s4))
    (hS4 : s4.heap.caches.Sound) (hJ4 : s4.jvmHeap = ⟨objs, []⟩)
    (hsub : ∀ q, q = nw ∨ q = ne ∨ q = sw ∨ q = se → ∀ (hp2 : HlStepHeap), hp2.caches.Sound →
      ∃ t, Jvm.runJvmRes sub0 25 HashLifeAlgorithm_makeCanonical_default_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell q)), (2, .i32 0), (3, .i32 1), (4, .null)] hp2 ⟨objs, []⟩) =
        some (.ext (.macroCell q), t) ∧ t.heap.caches.Sound ∧ t.jvmHeap = ⟨objs, []⟩) :
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooksOf (hlStepHooksOf (hlStepHooksOf sub0))) 110 HashLifeAlgorithm_makeCanonical_2_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell (.cellNode hh nw ne sw se))), (2, .i32 1)] hp ⟨objs, []⟩) =
        some (.ext (.macroCell (.cellNode hh nw ne sw se)), endSt) ∧
      endSt.heap.caches.Sound ∧ endSt.jvmHeap = ⟨objs, []⟩ := by
  cases hlook4 : hlsAssocLookup s4.heap.caches.canonCell (.cellNode hh nw ne sw se) with
  | some v =>
    have hv : v = .cellNode hh nw ne sw se := hls_assocLookup_sound (f := id) hS4.canonCell hlook4
    subst hv
    generalize hlStepHooksOf (hlStepHooksOf sub0) = sub2 at hrun1 hrun2 hrun3 hrun4 ⊢
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · hls_norm; jvm_to_fast; hls_step
      rw [hlook]; hls_step
      rw [hcmp]; hls_step
      rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun1), hJ1]
      hls_step
      rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun2), hJ2]
      hls_step
      rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun3), hJ3]
      hls_step
      rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun4), hJ4]
      hls_step
      rw [← hmake]; hls_step
      rw [hls_runFast_invokevirtual (hls_cache_canonCell_hit hlook4)]
      hls_step
    · exact hS4
    · rfl
  | none =>
    obtain ⟨t1, ht1, hT1, hTJ1⟩ := hsub nw (Or.inl rfl) s4.heap hS4
    obtain ⟨t2, ht2, hT2, hTJ2⟩ := hsub ne (Or.inr (Or.inl rfl)) t1.heap hT1
    obtain ⟨t3, ht3, hT3, hTJ3⟩ := hsub sw (Or.inr (Or.inr (Or.inl rfl))) t2.heap hT2
    obtain ⟨t4, ht4, hT4, hTJ4⟩ := hsub se (Or.inr (Or.inr (Or.inr rfl))) t3.heap hT3
    obtain ⟨si, hsiEq, hsiHp, hsiJh⟩ :=
      hlStep_makeCanonical_2_nonempty_nocache hlook4 hcmp hmake ht1 hTJ1 ht2 hTJ2 ht3 hTJ3 ht4 hTJ4
    have hlam : ∃ sl,
        Jvm.runJvmRes (hlStepHooksOf (hlStepHooksOf sub0)) 120 HashLifeAlgorithm_canonicalCellNodeMap_lambda_0_prog
          (hlStepInitState [(0, .ext .algo), (1, .ext (.wrapper (.cellNode hh nw ne sw se)))] s4.heap ⟨objs, []⟩) =
          some (.ext (.macroCell (.cellNode hh nw ne sw se)), sl) ∧
        sl.heap = si.heap ∧ sl.jvmHeap = ⟨objs, []⟩ := by
      generalize hlStepHooksOf sub0 = sub1 at hsiEq ⊢
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · hls_norm; jvm_to_fast; hls_step
        rw [hls_runFast_invokespecial (hls_call_makeCanonical_2 hsiEq), hsiJh]
        hls_step
      · rfl
      · rfl
    obtain ⟨sl, hslEq, hslHp, hslJh⟩ := hlam
    generalize hlStepHooksOf (hlStepHooksOf sub0) = sub2 at hrun1 hrun2 hrun3 hrun4 hslEq ⊢
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · hls_norm; jvm_to_fast; hls_step
      rw [hlook]; hls_step
      rw [hcmp]; hls_step
      rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun1), hJ1]
      hls_step
      rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun2), hJ2]
      hls_step
      rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun3), hJ3]
      hls_step
      rw [hls_runFast_invokestatic (hls_call_makeCanonical_default hrun4), hJ4]
      hls_step
      rw [← hmake]; hls_step
      rw [hls_runFast_invokevirtual (hls_cache_canonCell_miss hlook4 hslEq)]
      hls_step
    · simp only [hslHp, hsiHp]
      exact ⟨fun p hp'' => by
        rcases List.mem_cons.mp hp'' with rfl | hmem
        · rfl
        · exact hT4.canonCell p hmem,
        hT4.canonL4, hT4.cellStep, hT4.l4Step, hT4.leafStep⟩
    · exact hslJh

theorem hlStep_makeCanonical_sound : ∀ (d : Nat), 4 ≤ d → d ≤ 30 →
    ∀ (recDepth : Nat), 6 * d + 8 ≤ recDepth →
    ∀ (m : Algorithm.MacroCell), Algorithm.WFd m d → Algorithm.HashOK m →
    ∀ (hp : HlStepHeap), hp.caches.Sound →
    ∀ (jh : Jvm.JvmHeap HlStepExt), jh.statics = [] →
    (∃ endSt,
      Jvm.runJvmResWithHandlers (hlStepHooks recDepth) HashLifeAlgorithm_makeCanonical_handlers (fun _ _ => none)
        120 HashLifeAlgorithm_makeCanonical_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)), (2, .i32 1)] hp jh) =
        some (.returned (.ext (.macroCell m)), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.jvmHeap = jh) ∧
    (∀ hh nw ne sw se, m = .cellNode hh nw ne sw se →
      ∀ (useCache : Bool),
      (useCache = false → hlsAssocLookup hp.caches.canonCell m = none) →
      ∃ endSt,
        Jvm.runJvmRes (hlStepHooks recDepth) 110 HashLifeAlgorithm_makeCanonical_2_prog
          (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)),
            (2, .i32 (if useCache then 1 else 0))] hp jh) =
          some (.ext (.macroCell m), endSt) ∧
        endSt.heap.caches.Sound ∧
        endSt.jvmHeap = jh) := by
  intro d
  induction d with
  | zero => intro h4; omega
  | succ k ih =>
    intro h4 h30 recDepth hrec m hwf hok hp hsound jh hstat
    obtain ⟨objs, rfl⟩ : ∃ objs, jh = ⟨objs, []⟩ := ⟨jh.objects, by cases jh; simp_all⟩
    have hchildDef : 4 ≤ k → ∀ (rd : Nat), 6 * k + 9 ≤ rd →
        ∀ (q : Algorithm.MacroCell), Algorithm.WFd q k → Algorithm.HashOK q →
        ∀ (hqHp : HlStepHeap), hqHp.caches.Sound →
        ∃ s', Jvm.runJvmRes (hlStepHooks rd) 25 HashLifeAlgorithm_makeCanonical_default_prog
          (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell q)), (2, .i32 0), (3, .i32 1), (4, .null)] hqHp ⟨objs, []⟩) =
          some (.ext (.macroCell q), s') ∧ s'.heap.caches.Sound ∧ s'.jvmHeap = ⟨objs, []⟩ := by
      intro hk4 rd hrd q hqwf hqok hqHp hqS
      obtain ⟨r', rfl⟩ : ∃ r', rd = r' + 1 := ⟨rd - 1, by omega⟩
      obtain ⟨s1, hrun1, hS1, hJ1⟩ := (ih hk4 (by omega) r' (by omega) q hqwf hqok hqHp hqS ⟨objs, []⟩ rfl).1
      change ∃ s', Jvm.runJvmRes (hlStepHooksOf (hlStepHooks r')) 25 _ _ = _ ∧ _ ∧ _
      generalize hlStepHooks r' = sub at hrun1 ⊢
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · hls_norm; jvm_to_fast; hls_step
        rw [hls_runFast_invokespecial (hls_call_makeCanonical_0 hrun1)]
        hls_step
      · exact hS1
      · exact hJ1
    have hcell : ∀ hh nw ne sw se, m = .cellNode hh nw ne sw se →
        ∀ (useCache : Bool) (rd : Nat), 6 * (k + 1) + 6 ≤ rd →
        ∀ (hp' : HlStepHeap), hp'.caches.Sound →
        (useCache = false → hlsAssocLookup hp'.caches.canonCell m = none) →
        ∃ endSt,
          Jvm.runJvmRes (hlStepHooks rd) 110 HashLifeAlgorithm_makeCanonical_2_prog
            (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)),
              (2, .i32 (if useCache then 1 else 0))] hp' ⟨objs, []⟩) =
            some (.ext (.macroCell m), endSt) ∧
          endSt.heap.caches.Sound ∧
          endSt.jvmHeap = ⟨objs, []⟩ := by
      intro hh nw ne sw se hm useCache rd hrd hp' hs' hmiss'
      subst hm
      have ⟨_, h1, h2, h3, h4'⟩ := hwf
      have hk4 : 4 ≤ k := Algorithm.WFd_ge_four h1
      have hmake : Algorithm.MacroCell.cellNode hh nw ne sw se = Algorithm.makeCellNode nw ne sw se :=
        Algorithm.cellNode_eq_make hok
      have ⟨_, hok1, hok2, hok3, hok4⟩ := hok
      obtain ⟨r, rfl⟩ : ∃ r, rd = r + 3 := ⟨rd - 3, by omega⟩
      cases hlook : hlsAssocLookup hp'.caches.canonCell (.cellNode hh nw ne sw se) with
      | some v =>
        cases useCache with
        | false => rw [hmiss' rfl] at hlook; cases hlook
        | true =>
          have hv : v = .cellNode hh nw ne sw se := hls_assocLookup_sound (f := id) hs'.canonCell hlook
          subst hv
          change ∃ endSt, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 2))) 110 _ _ = _ ∧ _ ∧ _
          generalize hlStepHooks (r + 2) = sub
          apply Exists.intro; refine ⟨?_, ?_, ?_⟩
          · hls_norm; jvm_to_fast; hls_step
            rw [hlook]; hls_step
          · exact hs'
          · rfl
      | none =>
        by_cases hsz0 : (Algorithm.MacroCell.cellNode hh nw ne sw se).size = 0
        · have hemp := hls_empty_WFd_eq_emptyNode hwf hok h30 hsz0
          have hnwE : nw = Algorithm.emptyNode k := by
            have hs0 : Algorithm.macroCellSize (.cellNode hh nw ne sw se) = 0 := by
              rw [← hls_macroCell_size_eq_nat hwf h30, hsz0]; rfl
            rw [Algorithm.macroCellSize_cellNode] at hs0
            exact Algorithm.eq_emptyNode_of_size_zero h1 hok1 (by omega)
          have heqChildren : Algorithm.makeCellNode nw nw nw nw = .cellNode hh nw ne sw se := by
            rw [hemp, hnwE]
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
            rfl
          obtain ⟨s1, hrun1, hS1, hJ1⟩ := hchildDef hk4 (r + 2) (by omega) nw h1 hok1 hp' hs'
          cases useCache with
          | false =>
            obtain ⟨endSt, hr, hh', hj'⟩ :=
              hlStep_makeCanonical_2_empty_nocache (sub := hlStepHooks (r + 2)) hlook hsz0 heqChildren hrun1 hJ1
            exact ⟨endSt, hr, hh' ▸ hS1, hj'⟩
          | true =>
            exact hlStep_makeCanonical_2_empty_cached (sub0 := hlStepHooks r) hlook hsz0 heqChildren hrun1 hS1 hJ1
              (fun hp2 hS2 => hchildDef hk4 r (by omega) nw h1 hok1 hp2 hS2)
        · have hszLt : (Algorithm.MacroCell.cellNode hh nw ne sw se).size.toNat < 2 ^ 63 := by
            rw [hls_macroCell_size_eq_nat hwf h30]
            have hle := Algorithm.macroCellSize_le_pow hwf
            have hpow : 4 ^ (k + 1) ≤ 4 ^ 30 := Nat.pow_le_pow_right (by decide) h30
            have hbound : (4 : Nat) ^ 30 < 2 ^ 63 := by decide
            omega
          have hcmp := hls_lcmp_pos_eq_one hsz0 hszLt
          obtain ⟨s1, hrun1, hS1, hJ1⟩ := hchildDef hk4 (r + 2) (by omega) nw h1 hok1 hp' hs'
          obtain ⟨s2, hrun2, hS2, hJ2⟩ := hchildDef hk4 (r + 2) (by omega) ne h2 hok2 s1.heap hS1
          obtain ⟨s3, hrun3, hS3, hJ3⟩ := hchildDef hk4 (r + 2) (by omega) sw h3 hok3 s2.heap hS2
          obtain ⟨s4, hrun4, hS4, hJ4⟩ := hchildDef hk4 (r + 2) (by omega) se h4' hok4 s3.heap hS3
          cases useCache with
          | false =>
            obtain ⟨endSt, hr, hh', hj'⟩ :=
              hlStep_makeCanonical_2_nonempty_nocache (sub := hlStepHooks (r + 2)) hlook hcmp hmake hrun1 hJ1
                hrun2 hJ2 hrun3 hJ3 hrun4 hJ4
            exact ⟨endSt, hr, hh' ▸ hS4, hj'⟩
          | true =>
            exact hlStep_makeCanonical_2_nonempty_cached (sub0 := hlStepHooks r) hlook hcmp hmake hrun1 hJ1
              hrun2 hJ2 hrun3 hJ3 hrun4 hS4 hJ4 (fun q hq hp2 hS2 => by
                rcases hq with rfl | rfl | rfl | rfl
                · exact hchildDef hk4 r (by omega) q h1 hok1 hp2 hS2
                · exact hchildDef hk4 r (by omega) q h2 hok2 hp2 hS2
                · exact hchildDef hk4 r (by omega) q h3 hok3 hp2 hS2
                · exact hchildDef hk4 r (by omega) q h4' hok4 hp2 hS2)
    constructor
    · obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 2 := ⟨recDepth - 2, by omega⟩
      cases m with
      | level4Node hh nw ne sw se =>
        obtain ⟨s1, hrun1, hS1, hJ1⟩ := hlStep_makeCanonical_1_sound r (by omega) nw ne sw se hh true hp hsound ⟨objs, []⟩
        simp only [↓reduceIte] at hrun1
        have hacc : ∃ sa,
            Jvm.runJvmRes (hlStepHooks (r + 1)) 15 HashLifeAlgorithm_access_makeCanonical_prog
              (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell (.level4Node hh nw ne sw se))), (2, .i32 1)] hp ⟨objs, []⟩) =
              some (.ext (.macroCell (.level4Node hh nw ne sw se)), sa) ∧
            sa.heap = s1.heap ∧ sa.jvmHeap = s1.jvmHeap := by
          change ∃ sa, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks r)) 15 _ _ = _ ∧ _ ∧ _
          generalize hlStepHooks r = sub at hrun1 ⊢
          apply Exists.intro; refine ⟨?_, ?_, ?_⟩
          · hls_norm; jvm_to_fast; hls_step
            rw [hls_runFast_invokespecial (hls_call_makeCanonical_1 hrun1)]
            hls_step
          · rfl
          · rfl
        obtain ⟨sa, hsaEq, hsaHp, hsaJh⟩ := hacc
        change ∃ endSt, Jvm.runJvmResWithHandlers (hlStepHooksOf (hlStepHooks (r + 1))) _ _ 120 _ _ = _ ∧ _ ∧ _
        generalize hlStepHooks (r + 1) = sub1 at hsaEq ⊢
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · hls_norm; jvm_to_fast; hls_step
          rw [hls_runFastH_invokestatic (hls_call_access_makeCanonical hsaEq)]
          hls_step
        · simp only [hsaHp]; exact hS1
        · exact hsaJh.trans hJ1
      | cellNode hh nw ne sw se =>
        obtain ⟨s1, hrun1, hS1, hJ1⟩ := hcell hh nw ne sw se rfl true r (by omega) hp hsound (fun h => by cases h)
        simp only [↓reduceIte] at hrun1
        have hacc : ∃ sa,
            Jvm.runJvmRes (hlStepHooks (r + 1)) 15 HashLifeAlgorithm_access_makeCanonical_1_prog
              (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell (.cellNode hh nw ne sw se))), (2, .i32 1)] hp ⟨objs, []⟩) =
              some (.ext (.macroCell (.cellNode hh nw ne sw se)), sa) ∧
            sa.heap = s1.heap ∧ sa.jvmHeap = s1.jvmHeap := by
          change ∃ sa, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks r)) 15 _ _ = _ ∧ _ ∧ _
          generalize hlStepHooks r = sub at hrun1 ⊢
          apply Exists.intro; refine ⟨?_, ?_, ?_⟩
          · hls_norm; jvm_to_fast; hls_step
            rw [hls_runFast_invokespecial (hls_call_makeCanonical_2 hrun1)]
            hls_step
          · rfl
          · rfl
        obtain ⟨sa, hsaEq, hsaHp, hsaJh⟩ := hacc
        change ∃ endSt, Jvm.runJvmResWithHandlers (hlStepHooksOf (hlStepHooks (r + 1))) _ _ 120 _ _ = _ ∧ _ ∧ _
        generalize hlStepHooks (r + 1) = sub1 at hsaEq ⊢
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · hls_norm; jvm_to_fast; hls_step
          rw [hls_runFastH_invokestatic (hls_call_access_makeCanonical_1 hsaEq)]
          hls_step
        · simp only [hsaHp]; exact hS1
        · exact hsaJh.trans hJ1
    · intro hh nw ne sw se hm useCache hmiss
      exact hcell hh nw ne sw se hm useCache recDepth (by omega) hp hsound hmiss

/-! #### 3.3: `HashLifeAlgorithm` Full Stepping Soundness (C1) -/

private theorem hlStep_computeNextGeneration_1_1_init_sound (sub : Jvm.JvmHooks HlStepExt HlStepHeap)
    (objs : Array (Jvm.HeapObj HlStepExt)) (hp : HlStepHeap) :
    let cls11 := "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeNextGeneration$1$1"
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooksOf sub) 15 HashLifeAlgorithm_computeNextGeneration_1_1_init_prog
        (hlStepInitState [(0, .heapRef objs.size), (1, .ext .algo)] hp ⟨objs.push (.instance cls11 []), []⟩) =
        some (.unit, endSt) ∧
      endSt.heap = hp ∧
      endSt.jvmHeap = ⟨objs.push (.instance cls11 [("this$0", .ext .algo)]), []⟩ := by
  dsimp only
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
    rw [hls_runFast_step_nonbranch rfl (by simp) (hls_step_putfield_fresh rfl)]
    hls_step
    rw [hls_runFast_invokespecial (hls_step_object_init_heap (hls_get_push objs _))]
    hls_step
  · rfl
  · rfl

private theorem hlStep_computeNextGeneration_1_1_invoke_sound (recDepth : Nat) (hrec : 4 ≤ recDepth)
    (addr : Nat) (leaf : UInt64) (hp : HlStepHeap) (hsound : hp.caches.Sound)
    (jh : Jvm.JvmHeap HlStepExt)
    (hget : jh.get? addr = some (.instance
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeNextGeneration$1$1" [("this$0", .ext .algo)])) :
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooks recDepth) 20 HashLifeAlgorithm_computeNextGeneration_1_1_invoke_prog
        (hlStepInitState [(0, .heapRef addr), (1, .i64 leaf)] hp jh) =
        some (.boxedInt (Algorithm.computeLeafNextGen8x8BranchUInt leaf), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 4 := ⟨recDepth - 4, by omega⟩
  obtain ⟨s1, hrun1, hS1, hJ1⟩ := hlStep_computeNextGenerationMemoized_sound (r + 2) (by omega) leaf hp hsound jh
  have hacc : ∃ sa,
      Jvm.runJvmRes (hlStepHooks (r + 3)) 15 HashLifeAlgorithm_access_computeNextGenerationMemoized_prog
        (hlStepInitState [(0, .ext .algo), (1, .i64 leaf)] hp jh) =
        some (.i32 (Algorithm.computeLeafNextGen8x8BranchUInt leaf), sa) ∧
      sa.heap = s1.heap ∧ sa.jvmHeap = s1.jvmHeap := by
    change ∃ sa, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 2))) 15 _ _ = _ ∧ _ ∧ _
    generalize hlStepHooks (r + 2) = sub at hrun1 ⊢
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · hls_norm; jvm_to_fast; hls_step
      rw [hls_runFast_invokespecial (hls_call_computeNextGenMemoized hrun1)]
      hls_step
    · rfl
    · rfl
  obtain ⟨sa, hsaEq, hsaHp, hsaJh⟩ := hacc
  change ∃ endSt, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 3))) 20 _ _ = _ ∧ _ ∧ _
  generalize hlStepHooks (r + 3) = sub1 at hsaEq ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
    rw [hls_runFast_step_nonbranch rfl (by simp) (hls_step_getfield_heap hget rfl)]
    hls_step
    rw [hls_runFast_invokestatic (hls_call_access_computeNextGenMemoized hsaEq)]
    hls_step
  · simp only [hsaHp]; exact hS1
  · exact hsaJh.trans hJ1

private theorem hlStep_computeNextGeneration_l4_false_sound (recDepth : Nat) (hrec : 6 ≤ recDepth)
    (nw ne sw se : UInt64) (hh : UInt32) (hp : HlStepHeap) (hsound : hp.caches.Sound)
    (objs : Array (Jvm.HeapObj HlStepExt)) :
    let m := Algorithm.MacroCell.level4Node hh nw ne sw se
    ∃ endSt,
      Jvm.runJvmResWithHandlers (hlStepHooks recDepth) HashLifeAlgorithm_computeNextGeneration_handlers (fun _ _ => none)
        120 HashLifeAlgorithm_computeNextGeneration_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)), (2, .i32 0)] hp ⟨objs, []⟩) =
        some (.returned (.i64 (Algorithm.stepLevel4Node m)), endSt) ∧
      endSt.heap.caches.Sound ∧
      HlHeapExtends ⟨objs, []⟩ endSt.jvmHeap := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 6 := ⟨recDepth - 6, by omega⟩
  dsimp only
  obtain ⟨sc, hscEq, hscS, hscJ⟩ := hlStep_makeCanonical_default_1_sound (r + 5) (by omega) nw ne sw se hh hp hsound ⟨objs, []⟩
  obtain ⟨sInit, hInitEq, hInitHp, hInitJh⟩ := hlStep_computeNextGeneration_1_1_init_sound (hlStepHooks (r + 4)) objs sc.heap
  let jh1 : Jvm.JvmHeap HlStepExt :=
    ⟨objs.push (.instance "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeNextGeneration$1$1" [("this$0", .ext .algo)]), []⟩
  have hget1 : jh1.get? objs.size = some (.instance
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeNextGeneration$1$1" [("this$0", .ext .algo)]) :=
    hls_get_push objs _
  let c0 := centeredSubnodeLevel3Model nw
  let c1 := centeredHorizontalSubnodeLevel3Model nw ne
  let c2 := centeredSubnodeLevel3Model ne
  let c3 := centeredVerticalSubnodeLevel3Model nw sw
  let c4 := centeredSubSubnodeLevel4Model nw ne sw se
  let c5 := centeredVerticalSubnodeLevel3Model ne se
  let c6 := centeredSubnodeLevel3Model sw
  let c7 := centeredHorizontalSubnodeLevel3Model sw se
  let c8 := centeredSubnodeLevel3Model se
  obtain ⟨sl1, hsl1, hS1, hJ1⟩ := hlStep_computeNextGeneration_1_1_invoke_sound (r + 5) (by omega)
    objs.size (packLeafNodeModel c0 c1 c3 c4) sc.heap hscS jh1 hget1
  obtain ⟨sl2, hsl2, hS2, hJ2⟩ := hlStep_computeNextGeneration_1_1_invoke_sound (r + 5) (by omega)
    objs.size (packLeafNodeModel c1 c2 c4 c5) sl1.heap hS1 jh1 hget1
  obtain ⟨sl3, hsl3, hS3, hJ3⟩ := hlStep_computeNextGeneration_1_1_invoke_sound (r + 5) (by omega)
    objs.size (packLeafNodeModel c3 c4 c6 c7) sl2.heap hS2 jh1 hget1
  obtain ⟨sl4, hsl4, hS4, hJ4⟩ := hlStep_computeNextGeneration_1_1_invoke_sound (r + 5) (by omega)
    objs.size (packLeafNodeModel c4 c5 c7 c8) sl3.heap hS3 jh1 hget1
  have hmodel : packLeafNodeModel
      (Algorithm.computeLeafNextGen8x8BranchUInt (packLeafNodeModel c0 c1 c3 c4))
      (Algorithm.computeLeafNextGen8x8BranchUInt (packLeafNodeModel c1 c2 c4 c5))
      (Algorithm.computeLeafNextGen8x8BranchUInt (packLeafNodeModel c3 c4 c6 c7))
      (Algorithm.computeLeafNextGen8x8BranchUInt (packLeafNodeModel c4 c5 c7 c8)) =
      Algorithm.stepLevel4Node (.level4Node hh nw ne sw se) := by
    have h := hls_stepLevel4_model_eq nw ne sw se
    dsimp only [computeLevel4NextGenerationModel] at h
    have hhi : Algorithm.stepLevel4Node (Algorithm.makeLevel4Node nw ne sw se) =
        Algorithm.stepLevel4Node (.level4Node hh nw ne sw se) := by
      unfold Algorithm.makeLevel4Node Algorithm.stepLevel4Node; rfl
    rw [hhi] at h
    exact h
  change ∃ endSt, Jvm.runJvmResWithHandlers (hlStepHooksOf (hlStepHooks (r + 5))) _ _ 120 _ _ = _ ∧ _ ∧ _
  have hInitEq' : Jvm.runJvmRes (hlStepHooks (r + 5)) 15 HashLifeAlgorithm_computeNextGeneration_1_1_init_prog
      (hlStepInitState [(0, .heapRef objs.size), (1, .ext .algo)] sc.heap
        ⟨objs.push (.instance "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeNextGeneration$1$1" []), []⟩) =
      some (.unit, sInit) := hInitEq
  generalize hlStepHooks (r + 5) = sub at hscEq hInitEq' hsl1 hsl2 hsl3 hsl4 ⊢
  generalize Algorithm.computeLeafNextGen8x8BranchUInt (packLeafNodeModel c0 c1 c3 c4) = rNw at hsl1 hmodel
  generalize Algorithm.computeLeafNextGen8x8BranchUInt (packLeafNodeModel c1 c2 c4 c5) = rNe at hsl2 hmodel
  generalize Algorithm.computeLeafNextGen8x8BranchUInt (packLeafNodeModel c3 c4 c6 c7) = rSw at hsl3 hmodel
  generalize Algorithm.computeLeafNextGen8x8BranchUInt (packLeafNodeModel c4 c5 c7 c8) = rSe at hsl4 hmodel
  generalize Algorithm.stepLevel4Node (.level4Node hh nw ne sw se) = resL4 at hmodel ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
    rw [hls_runFastH_invokestatic (hls_call_makeCanonical_default_1 hscEq), hscJ]
    hls_step
    rw [hls_runFastH_invokespecial (hls_call_computeNextGen_1_1_init hInitEq'), hInitHp, hInitJh]
    rw [hls_runFastH_step_nonbranch _ _ _ _ _ _ _ _ _ rfl (by simp) (hls_step_checkcast_heap hget1 rfl) rfl]
    rw [hls_runFastH_invokestatic (hls_call_computeLevel4NextGen hsl1 (by rw [hJ1]; exact hsl2)
      (by rw [hJ2]; exact hsl3) (by rw [hJ3]; exact hsl4)), hmodel]
    hls_step
  · exact hS4
  · rw [hJ4]; exact hls_heapExtends_push objs _

theorem hlStep_computeNextGeneration_l4_sound (recDepth : Nat) (hrec : 8 ≤ recDepth)
    (nw ne sw se : UInt64) (hh : UInt32) (useCache : Bool)
    (hp : HlStepHeap) (hsound : hp.caches.Sound)
    (jh : Jvm.JvmHeap HlStepExt) (hstat : jh.statics = []) :
    let m := Algorithm.MacroCell.level4Node hh nw ne sw se
    ∃ endSt,
      Jvm.runJvmResWithHandlers (hlStepHooks recDepth) HashLifeAlgorithm_computeNextGeneration_handlers (fun _ _ => none)
        120 HashLifeAlgorithm_computeNextGeneration_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)),
          (2, .i32 (if useCache then 1 else 0))] hp jh) =
        some (.returned (.i64 (Algorithm.stepLevel4Node m)), endSt) ∧
      endSt.heap.caches.Sound ∧
      HlHeapExtends jh endSt.jvmHeap := by
  obtain ⟨objs, rfl⟩ : ∃ objs, jh = ⟨objs, []⟩ := ⟨jh.objects, by cases jh; simp_all⟩
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 8 := ⟨recDepth - 8, by omega⟩
  dsimp only
  cases useCache with
  | false => exact hlStep_computeNextGeneration_l4_false_sound (r + 8) (by omega) nw ne sw se hh hp hsound objs
  | true =>
    obtain ⟨sc, hscEq, hscS, hscJ⟩ := hlStep_makeCanonical_default_1_sound (r + 7) (by omega) nw ne sw se hh hp hsound ⟨objs, []⟩
    have haccMap : ∃ sm,
        Jvm.runJvmRes (hlStepHooks (r + 7)) 10 HashLifeAlgorithm_access_getLevel4NodeMap_p_prog
          (hlStepInitState [(0, .ext .algo)] sc.heap ⟨objs, []⟩) =
          some (.ext (.cache "l4Step"), sm) ∧
        sm.heap = sc.heap ∧ sm.jvmHeap = ⟨objs, []⟩ := by
      change ∃ sm, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 6))) 10 _ _ = _ ∧ _ ∧ _
      generalize hlStepHooks (r + 6) = sub0
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · hls_norm; jvm_to_fast; hls_step
      · rfl
      · rfl
    obtain ⟨sm, hsmEq, hsmHp, hsmJh⟩ := haccMap
    cases hlook : hlsAssocLookup sc.heap.caches.l4Step (.level4Node hh nw ne sw se) with
    | some v =>
      have hv : v = Algorithm.stepLevel4Node (.level4Node hh nw ne sw se) :=
        hls_assocLookup_sound hscS.l4Step hlook
      subst hv
      change ∃ endSt, Jvm.runJvmResWithHandlers (hlStepHooksOf (hlStepHooks (r + 7))) _ _ 120 _ _ = _ ∧ _ ∧ _
      generalize hlStepHooks (r + 7) = sub at hscEq hsmEq ⊢
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · hls_norm; jvm_to_fast; hls_step
        rw [hls_runFastH_invokestatic (hls_call_makeCanonical_default_1 hscEq), hscJ]
        hls_step
        rw [hls_runFastH_invokestatic (hls_call_access_getLevel4NodeMap_p hsmEq), hsmHp, hsmJh]
        hls_step
        rw [hls_runFastH_invokevirtual (hls_cache_l4Step_hit hlook)]
        hls_step
      · exact hscS
      · exact HlHeapExtends.refl _
    | none =>
      obtain ⟨sf, hsfEq, hsfS, hsfJ⟩ :=
        hlStep_computeNextGeneration_l4_false_sound (r + 6) (by omega) nw ne sw se hh sc.heap hscS objs
      have hlam : ∃ sl,
          Jvm.runJvmRes (hlStepHooks (r + 7)) 140 HashLifeAlgorithm_level4NodeMap_lambda_0_prog
            (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell (.level4Node hh nw ne sw se)))] sc.heap ⟨objs, []⟩) =
            some (.boxedULong (Algorithm.stepLevel4Node (.level4Node hh nw ne sw se)), sl) ∧
          sl.heap = sf.heap ∧ sl.jvmHeap = sf.jvmHeap := by
        change ∃ sl, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 6))) 140 _ _ = _ ∧ _ ∧ _
        generalize hlStepHooks (r + 6) = sub0 at hsfEq ⊢
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · hls_norm; jvm_to_fast; hls_step
          rw [hls_runFast_invokespecial (hls_call_computeNextGen_l4 hsfEq)]
          hls_step
        · rfl
        · rfl
      obtain ⟨sl, hslEq, hslHp, hslJh⟩ := hlam
      change ∃ endSt, Jvm.runJvmResWithHandlers (hlStepHooksOf (hlStepHooks (r + 7))) _ _ 120 _ _ = _ ∧ _ ∧ _
      generalize hlStepHooks (r + 7) = sub at hscEq hsmEq hslEq ⊢
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · hls_norm; jvm_to_fast; hls_step
        rw [hls_runFastH_invokestatic (hls_call_makeCanonical_default_1 hscEq), hscJ]
        hls_step
        rw [hls_runFastH_invokestatic (hls_call_access_getLevel4NodeMap_p hsmEq), hsmHp, hsmJh]
        hls_step
        rw [hls_runFastH_invokevirtual (hls_cache_l4Step_miss hlook hslEq)]
        hls_step
      · simp only [hslHp]
        exact ⟨hsfS.canonCell, hsfS.canonL4, hsfS.cellStep, fun p hp'' => by
          rcases List.mem_cons.mp hp'' with rfl | hmem
          · rfl
          · exact hsfS.l4Step p hmem, hsfS.leafStep⟩
      · rw [hslJh]; exact hsfJ

private theorem hlStep_computeNextGeneration_l4_default_sound (recDepth : Nat) (hrec : 9 ≤ recDepth)
    (nw ne sw se : UInt64) (hh : UInt32) (hp : HlStepHeap) (hsound : hp.caches.Sound)
    (jh : Jvm.JvmHeap HlStepExt) (hstat : jh.statics = []) :
    let m := Algorithm.MacroCell.level4Node hh nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooks recDepth) 25 HashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)), (2, .i32 0), (3, .i32 1), (4, .null)] hp jh) =
        some (.i64 (Algorithm.stepLevel4Node m), endSt) ∧
      endSt.heap.caches.Sound ∧
      HlHeapExtends jh endSt.jvmHeap := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 9 := ⟨recDepth - 9, by omega⟩
  obtain ⟨s1, hrun1, hS1, hJ1⟩ := hlStep_computeNextGeneration_l4_sound (r + 8) (by omega) nw ne sw se hh true hp hsound jh hstat
  simp only [↓reduceIte] at hrun1
  change ∃ endSt, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 8))) 25 _ _ = _ ∧ _ ∧ _
  generalize hlStepHooks (r + 8) = sub at hrun1 ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
    rw [hls_runFast_invokespecial (hls_call_computeNextGen_l4 hrun1)]
    hls_step
  · exact hS1
  · exact hJ1

private theorem hlStep_centeredSubnode_1_sound (sub : Jvm.JvmHooks HlStepExt HlStepHeap)
    {d : Nat} {m : Algorithm.MacroCell} (hwf : Algorithm.WFd m (d + 1)) (hd : 4 ≤ d)
    (hp : HlStepHeap) (objs : Array (Jvm.HeapObj HlStepExt)) :
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooksOf sub) 90 HashLifeAlgorithmKt_centeredSubnode_1_prog
        (hlStepInitState [(0, .ext (.macroCell m))] hp ⟨objs, []⟩) =
        some (.ext (.macroCell (Algorithm.centeredSubnode m)), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = ⟨objs, []⟩ := by
  cases m with
  | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at hwf; omega
  | cellNode hh nw ne sw se =>
    have ⟨_, h1, h2, h3, h4⟩ := hwf
    cases nw with
    | level4Node _ _ _ _ _ =>
      dsimp only [Algorithm.WFd] at h1; subst h1
      cases ne with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h2; omega | level4Node _ _ _ _ _ =>
      cases sw with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h3; omega | level4Node _ _ _ _ _ =>
      cases se with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h4; omega | level4Node _ _ _ _ _ =>
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · hls_norm; jvm_to_fast; hls_step
      · rfl
      · rfl
    | cellNode _ _ _ _ _ =>
      have ⟨hlev1, _, _, _, _⟩ := h1
      cases ne with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h2; omega | cellNode _ _ _ _ _ =>
      cases sw with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h3; omega | cellNode _ _ _ _ _ =>
      cases se with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h4; omega | cellNode _ _ _ _ _ =>
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · hls_norm; jvm_to_fast; hls_step
      · rfl
      · rfl

private theorem hlStep_access_centeredSubnode_sound (recDepth : Nat) (hrec : 2 ≤ recDepth)
    {d : Nat} {m : Algorithm.MacroCell} (hwf : Algorithm.WFd m (d + 1)) (hd : 4 ≤ d)
    (hp : HlStepHeap) (objs : Array (Jvm.HeapObj HlStepExt)) :
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooks recDepth) 15 HashLifeAlgorithmKt_access_centeredSubnode_prog
        (hlStepInitState [(0, .ext (.macroCell m))] hp ⟨objs, []⟩) =
        some (.ext (.macroCell (Algorithm.centeredSubnode m)), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = ⟨objs, []⟩ := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 2 := ⟨recDepth - 2, by omega⟩
  obtain ⟨s1, hrun1, hH1, hJ1⟩ := hlStep_centeredSubnode_1_sound (hlStepHooks r) hwf hd hp objs
  change ∃ endSt, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 1))) 15 _ _ = _ ∧ _ ∧ _
  change Jvm.runJvmRes (hlStepHooks (r + 1)) 90 _ _ = _ at hrun1
  generalize hlStepHooks (r + 1) = sub at hrun1 ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
    rw [hls_runFast_invokestatic (hls_call_centeredSubnode_1 hrun1)]
    hls_step
  · exact hH1
  · exact hJ1

private theorem hlStep_centeredHorizontal_1_sound (sub : Jvm.JvmHooks HlStepExt HlStepHeap)
    {d : Nat} {w e : Algorithm.MacroCell} (hw : Algorithm.WFd w (d + 1)) (he : Algorithm.WFd e (d + 1)) (hd : 4 ≤ d)
    (hp : HlStepHeap) (objs : Array (Jvm.HeapObj HlStepExt)) :
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooksOf sub) 90 HashLifeAlgorithmKt_centeredHorizontalSubnode_1_prog
        (hlStepInitState [(0, .ext (.macroCell w)), (1, .ext (.macroCell e))] hp ⟨objs, []⟩) =
        some (.ext (.macroCell (Algorithm.centeredHorizontalSubnode w e)), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = ⟨objs, []⟩ := by
  cases w with
  | level4Node _ _ _ _ _ => cases hw; omega
  | cellNode _ wnw wne wsw wse =>
    cases e with
    | level4Node _ _ _ _ _ => cases he; omega
    | cellNode _ enw ene esw ese =>
      have ⟨_, _, hw2, _, hw4⟩ := hw
      have ⟨_, he1, _, he3, _⟩ := he
      cases wne with
      | level4Node _ _ _ _ _ =>
        dsimp only [Algorithm.WFd] at hw2; subst hw2
        cases wse with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at hw4; omega | level4Node _ _ _ _ _ =>
        cases enw with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at he1; omega | level4Node _ _ _ _ _ =>
        cases esw with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at he3; omega | level4Node _ _ _ _ _ =>
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · hls_norm; jvm_to_fast; hls_step
        · rfl
        · rfl
      | cellNode _ _ _ _ _ =>
        have ⟨hlevW, _, _, _, _⟩ := hw2
        cases wse with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at hw4; omega | cellNode _ _ _ _ _ =>
        cases enw with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at he1; omega | cellNode _ _ _ _ _ =>
        cases esw with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at he3; omega | cellNode _ _ _ _ _ =>
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · hls_norm; jvm_to_fast; hls_step
        · rfl
        · rfl

private theorem hlStep_access_centeredHorizontal_sound (recDepth : Nat) (hrec : 2 ≤ recDepth)
    {d : Nat} {w e : Algorithm.MacroCell} (hw : Algorithm.WFd w (d + 1)) (he : Algorithm.WFd e (d + 1)) (hd : 4 ≤ d)
    (hp : HlStepHeap) (objs : Array (Jvm.HeapObj HlStepExt)) :
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooks recDepth) 15 HashLifeAlgorithmKt_access_centeredHorizontalSubnode_prog
        (hlStepInitState [(0, .ext (.macroCell w)), (1, .ext (.macroCell e))] hp ⟨objs, []⟩) =
        some (.ext (.macroCell (Algorithm.centeredHorizontalSubnode w e)), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = ⟨objs, []⟩ := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 2 := ⟨recDepth - 2, by omega⟩
  obtain ⟨s1, hrun1, hH1, hJ1⟩ := hlStep_centeredHorizontal_1_sound (hlStepHooks r) hw he hd hp objs
  change ∃ endSt, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 1))) 15 _ _ = _ ∧ _ ∧ _
  change Jvm.runJvmRes (hlStepHooks (r + 1)) 90 _ _ = _ at hrun1
  generalize hlStepHooks (r + 1) = sub at hrun1 ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
    rw [hls_runFast_invokestatic (hls_call_centeredHorizontal_1 hrun1)]
    hls_step
  · exact hH1
  · exact hJ1

private theorem hlStep_centeredVertical_1_sound (sub : Jvm.JvmHooks HlStepExt HlStepHeap)
    {d : Nat} {n s : Algorithm.MacroCell} (hn : Algorithm.WFd n (d + 1)) (hs : Algorithm.WFd s (d + 1)) (hd : 4 ≤ d)
    (hp : HlStepHeap) (objs : Array (Jvm.HeapObj HlStepExt)) :
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooksOf sub) 90 HashLifeAlgorithmKt_centeredVerticalSubnode_1_prog
        (hlStepInitState [(0, .ext (.macroCell n)), (1, .ext (.macroCell s))] hp ⟨objs, []⟩) =
        some (.ext (.macroCell (Algorithm.centeredVerticalSubnode n s)), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = ⟨objs, []⟩ := by
  cases n with
  | level4Node _ _ _ _ _ => cases hn; omega
  | cellNode _ nnw nne nsw nse =>
    cases s with
    | level4Node _ _ _ _ _ => cases hs; omega
    | cellNode _ snw sne ssw sse =>
      have ⟨_, _, _, hn3, hn4⟩ := hn
      have ⟨_, hs1, hs2, _, _⟩ := hs
      cases nsw with
      | level4Node _ _ _ _ _ =>
        dsimp only [Algorithm.WFd] at hn3; subst hn3
        cases nse with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at hn4; omega | level4Node _ _ _ _ _ =>
        cases snw with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at hs1; omega | level4Node _ _ _ _ _ =>
        cases sne with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at hs2; omega | level4Node _ _ _ _ _ =>
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · hls_norm; jvm_to_fast; hls_step
        · rfl
        · rfl
      | cellNode _ _ _ _ _ =>
        have ⟨hlevN, _, _, _, _⟩ := hn3
        cases nse with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at hn4; omega | cellNode _ _ _ _ _ =>
        cases snw with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at hs1; omega | cellNode _ _ _ _ _ =>
        cases sne with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at hs2; omega | cellNode _ _ _ _ _ =>
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · hls_norm; jvm_to_fast; hls_step
        · rfl
        · rfl

private theorem hlStep_access_centeredVertical_sound (recDepth : Nat) (hrec : 2 ≤ recDepth)
    {d : Nat} {n s : Algorithm.MacroCell} (hn : Algorithm.WFd n (d + 1)) (hs : Algorithm.WFd s (d + 1)) (hd : 4 ≤ d)
    (hp : HlStepHeap) (objs : Array (Jvm.HeapObj HlStepExt)) :
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooks recDepth) 15 HashLifeAlgorithmKt_access_centeredVerticalSubnode_prog
        (hlStepInitState [(0, .ext (.macroCell n)), (1, .ext (.macroCell s))] hp ⟨objs, []⟩) =
        some (.ext (.macroCell (Algorithm.centeredVerticalSubnode n s)), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = ⟨objs, []⟩ := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 2 := ⟨recDepth - 2, by omega⟩
  obtain ⟨s1, hrun1, hH1, hJ1⟩ := hlStep_centeredVertical_1_sound (hlStepHooks r) hn hs hd hp objs
  change ∃ endSt, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 1))) 15 _ _ = _ ∧ _ ∧ _
  change Jvm.runJvmRes (hlStepHooks (r + 1)) 90 _ _ = _ at hrun1
  generalize hlStepHooks (r + 1) = sub at hrun1 ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
    rw [hls_runFast_invokestatic (hls_call_centeredVertical_1 hrun1)]
    hls_step
  · exact hH1
  · exact hJ1

private theorem hlStep_access_centeredSubSubnode_sound (recDepth : Nat) (hrec : 3 ≤ recDepth)
    {d : Nat} {m : Algorithm.MacroCell} (hwf : Algorithm.WFd m (d + 2)) (hd : 4 ≤ d) (hd30 : d + 2 ≤ 30)
    (hp : HlStepHeap) (objs : Array (Jvm.HeapObj HlStepExt)) :
    ∃ endSt,
      Jvm.runJvmRes (hlStepHooks recDepth) 15 HashLifeAlgorithmKt_access_centeredSubSubnode_prog
        (hlStepInitState [(0, .ext (.macroCell m))] hp ⟨objs, []⟩) =
        some (.ext (.macroCell (Algorithm.centeredSubSubnode m)), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = ⟨objs, []⟩ := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 3 := ⟨recDepth - 3, by omega⟩
  have hsubWf : Algorithm.WFd (Algorithm.centeredSubnode m) (d + 1) :=
    (Algorithm.centeredSubnode_spec hwf (by omega) (by omega)).1
  obtain ⟨s1, hrun1, hH1, hJ1⟩ := hlStep_centeredSubnode_1_sound (hlStepHooks r) hwf (by omega) hp objs
  obtain ⟨s2, hrun2, hH2, hJ2⟩ := hlStep_centeredSubnode_1_sound (hlStepHooks r) hsubWf hd hp objs
  have hcss : ∃ sc,
      Jvm.runJvmRes (hlStepHooks (r + 2)) 25 HashLifeAlgorithmKt_centeredSubSubnode_prog
        (hlStepInitState [(0, .ext (.macroCell m))] hp ⟨objs, []⟩) =
        some (.ext (.macroCell (Algorithm.centeredSubSubnode m)), sc) ∧
      sc.heap = hp ∧ sc.jvmHeap = ⟨objs, []⟩ := by
    have hcellSub : ∃ hh' a b c d', Algorithm.centeredSubnode m = .cellNode hh' a b c d' := by
      cases hc : Algorithm.centeredSubnode m with
      | level4Node _ _ _ _ _ => rw [hc] at hsubWf; cases hsubWf; omega
      | cellNode hh' a b c d' => exact ⟨hh', a, b, c, d', rfl⟩
    obtain ⟨hh', a, b, c, d', hcEq⟩ := hcellSub
    unfold Algorithm.centeredSubSubnode
    rw [hcEq] at hrun1 hrun2 ⊢
    change ∃ sc, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 1))) 25 _ _ = _ ∧ _ ∧ _
    change Jvm.runJvmRes (hlStepHooks (r + 1)) 90 _ _ = _ at hrun1 hrun2
    generalize hlStepHooks (r + 1) = sub1 at hrun1 hrun2 ⊢
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · hls_norm; jvm_to_fast; hls_step
      rw [hls_runFast_invokestatic (hls_call_centeredSubnode_1 hrun1), hH1, hJ1]
      hls_step
      rw [hls_runFast_invokestatic (hls_call_centeredSubnode_1 hrun2), hH2, hJ2]
      hls_step
    · rfl
    · rfl
  obtain ⟨sc, hscEq, hscH, hscJ⟩ := hcss
  change ∃ endSt, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks (r + 2))) 15 _ _ = _ ∧ _ ∧ _
  generalize hlStepHooks (r + 2) = sub2 at hscEq ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
    rw [hls_runFast_invokestatic (hls_call_centeredSubSubnode hscEq)]
    hls_step
  · exact hscH
  · exact hscJ

/-- One-shot helper for `HashLifeAlgorithm_computeNextGeneration_1_prog` at `level == 5`, `useCache = false`. -/
private theorem hlStep_computeNextGen_cell_level5_nocache {sub : Jvm.JvmHooks HlStepExt HlStepHeap}
    {hh h1 h2 h3 h4 : UInt32}
    {nw1 ne1 sw1 se1 nw2 ne2 sw2 se2 nw3 ne3 sw3 se3 nw4 ne4 sw4 se4 : UInt64}
    {hp : HlStepHeap} {objs objsNw objsNe objsSw objsSe : Array (Jvm.HeapObj HlStepExt)}
    {sc sMid sNw sNe sSw sSe sFin : HlStepState}
    (hcan : Jvm.runJvmRes sub 25 HashLifeAlgorithm_makeCanonical_default_2_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell (.cellNode hh
        (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
        (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4)))),
        (2, .i32 0), (3, .i32 1), (4, .null)] hp ⟨objs, []⟩) =
      some (.ext (.macroCell (.cellNode hh
        (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
        (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))), sc))
    (hJcan : sc.jvmHeap = ⟨objs, []⟩)
    (hmid : Jvm.runJvmRes sub 15 HashLifeAlgorithmKt_access_centeredSubnode_prog
      (hlStepInitState [(0, .ext (.macroCell (.cellNode hh
        (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
        (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))))] sc.heap ⟨objs, []⟩) =
      some (.ext (.macroCell (Algorithm.makeLevel4Node se1 sw2 ne3 nw4)), sMid))
    (hJmid : sMid.jvmHeap = ⟨objs, []⟩)
    (hstepNw : Jvm.runJvmRes sub 25 HashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
      (hlStepInitState [(0, .ext .algo),
        (1, .ext (.macroCell (Algorithm.stepQuadrants (.cellNode hh
          (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
          (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).nw)),
        (2, .i32 0), (3, .i32 1), (4, .null)] sMid.heap ⟨objs, []⟩) =
      some (.i64 (Algorithm.stepLevel4Node (Algorithm.stepQuadrants (.cellNode hh
          (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
          (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).nw), sNw))
    (hJNw : sNw.jvmHeap = ⟨objsNw, []⟩)
    (hstepNe : Jvm.runJvmRes sub 25 HashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
      (hlStepInitState [(0, .ext .algo),
        (1, .ext (.macroCell (Algorithm.stepQuadrants (.cellNode hh
          (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
          (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).ne)),
        (2, .i32 0), (3, .i32 1), (4, .null)] sNw.heap ⟨objsNw, []⟩) =
      some (.i64 (Algorithm.stepLevel4Node (Algorithm.stepQuadrants (.cellNode hh
          (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
          (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).ne), sNe))
    (hJNe : sNe.jvmHeap = ⟨objsNe, []⟩)
    (hstepSw : Jvm.runJvmRes sub 25 HashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
      (hlStepInitState [(0, .ext .algo),
        (1, .ext (.macroCell (Algorithm.stepQuadrants (.cellNode hh
          (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
          (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).sw)),
        (2, .i32 0), (3, .i32 1), (4, .null)] sNe.heap ⟨objsNe, []⟩) =
      some (.i64 (Algorithm.stepLevel4Node (Algorithm.stepQuadrants (.cellNode hh
          (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
          (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).sw), sSw))
    (hJSw : sSw.jvmHeap = ⟨objsSw, []⟩)
    (hstepSe : Jvm.runJvmRes sub 25 HashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
      (hlStepInitState [(0, .ext .algo),
        (1, .ext (.macroCell (Algorithm.stepQuadrants (.cellNode hh
          (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
          (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).se)),
        (2, .i32 0), (3, .i32 1), (4, .null)] sSw.heap ⟨objsSw, []⟩) =
      some (.i64 (Algorithm.stepLevel4Node (Algorithm.stepQuadrants (.cellNode hh
          (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
          (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).se), sSe))
    (hJSe : sSe.jvmHeap = ⟨objsSe, []⟩)
    (hfin : Jvm.runJvmRes sub 25 HashLifeAlgorithm_makeCanonical_default_prog
      (hlStepInitState [(0, .ext .algo),
        (1, .ext (.macroCell (Algorithm.makeLevel4Node
          (Algorithm.stepLevel4Node (Algorithm.stepQuadrants (.cellNode hh
            (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
            (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).nw)
          (Algorithm.stepLevel4Node (Algorithm.stepQuadrants (.cellNode hh
            (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
            (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).ne)
          (Algorithm.stepLevel4Node (Algorithm.stepQuadrants (.cellNode hh
            (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
            (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).sw)
          (Algorithm.stepLevel4Node (Algorithm.stepQuadrants (.cellNode hh
            (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
            (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).se)))),
        (2, .i32 0), (3, .i32 1), (4, .null)] sSe.heap ⟨objsSe, []⟩) =
      some (.ext (.macroCell (Algorithm.makeLevel4Node
          (Algorithm.stepLevel4Node (Algorithm.stepQuadrants (.cellNode hh
            (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
            (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).nw)
          (Algorithm.stepLevel4Node (Algorithm.stepQuadrants (.cellNode hh
            (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
            (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).ne)
          (Algorithm.stepLevel4Node (Algorithm.stepQuadrants (.cellNode hh
            (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
            (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).sw)
          (Algorithm.stepLevel4Node (Algorithm.stepQuadrants (.cellNode hh
            (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
            (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4))).se))), sFin)) :
    let m5 : Algorithm.MacroCell :=
      .cellNode hh (.level4Node h1 nw1 ne1 sw1 se1) (.level4Node h2 nw2 ne2 sw2 se2)
                   (.level4Node h3 nw3 ne3 sw3 se3) (.level4Node h4 nw4 ne4 sw4 se4)
    ∃ endSt,
      Jvm.runJvmResWithHandlers (hlStepHooksOf sub) HashLifeAlgorithm_computeNextGeneration_1_handlers (fun _ _ => none)
        960 HashLifeAlgorithm_computeNextGeneration_1_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m5)), (2, .i32 0)] hp ⟨objs, []⟩) =
        some (.returned (.ext (.macroCell (Algorithm.makeLevel4Node
          (Algorithm.stepLevel4Node (Algorithm.stepQuadrants m5).nw)
          (Algorithm.stepLevel4Node (Algorithm.stepQuadrants m5).ne)
          (Algorithm.stepLevel4Node (Algorithm.stepQuadrants m5).sw)
          (Algorithm.stepLevel4Node (Algorithm.stepQuadrants m5).se)))), endSt) ∧
      endSt.heap.caches = sFin.heap.caches ∧ endSt.jvmHeap = sFin.jvmHeap := by
  dsimp only [Algorithm.stepQuadrants] at hstepNw hstepNe hstepSw hstepSe hfin ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
    rw [hls_runFastH_invokestatic (hls_call_makeCanonical_default_2 hcan), hJcan]
    hls_step; hls_step
    rw [hls_runFastH_invokestatic (hls_call_access_centeredSubnode hmid), hJmid]
    hls_step; hls_step
    have h48 : ((48 : UInt32) &&& 63).toUInt64 = 48 := rfl
    have h32 : ((32 : UInt32) &&& 63).toUInt64 = 32 := rfl
    have h16 : ((16 : UInt32) &&& 63).toUInt64 = 16 := rfl
    simp only [h48, h32, h16, hls_packLeaf_eq_centeredSubnodeLevel4]
    rw [hls_runFastH_invokestatic (hls_call_computeNextGen_l4_default hstepNw), hJNw]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_computeNextGen_l4_default hstepNe), hJNe]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_computeNextGen_l4_default hstepSw), hJSw]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_computeNextGen_l4_default hstepSe), hJSe]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_makeCanonical_default hfin)]
    hls_step
  · rfl
  · rfl

/-- One-shot helper for `HashLifeAlgorithm_computeNextGeneration_1_prog` at `level > 5`, `useCache = false`. -/
private theorem hlStep_computeNextGen_cell_gt5_nocache {sub : Jvm.JvmHooks HlStepExt HlStepHeap}
    {hh hnw hne hsw hse : UInt32}
    {a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 : Algorithm.MacroCell}
    {hp : HlStepHeap} {objs objsNw objsNe objsSw objsSe : Array (Jvm.HeapObj HlStepExt)}
    {sc s00 s01 s02 s10 s11 s12 s20 s21 s22 sNw sNe sSw sSe sFin : HlStepState}
    (hlevNe5 : ((Algorithm.MacroCell.cellNode hh
      (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4)
      (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)).level == 5) = false)
    (hcan : Jvm.runJvmRes sub 25 HashLifeAlgorithm_makeCanonical_default_2_prog
      (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell (.cellNode hh
        (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4)
        (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))),
        (2, .i32 0), (3, .i32 1), (4, .null)] hp ⟨objs, []⟩) =
      some (.ext (.macroCell (.cellNode hh
        (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4)
        (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4))), sc))
    (hJcan : sc.jvmHeap = ⟨objs, []⟩)
    (h00 : Jvm.runJvmRes sub 15 HashLifeAlgorithmKt_access_centeredSubnode_prog
      (hlStepInitState [(0, .ext (.macroCell (.cellNode hnw a1 a2 a3 a4)))] sc.heap ⟨objs, []⟩) =
      some (.ext (.macroCell (Algorithm.centeredSubnode (.cellNode hnw a1 a2 a3 a4))), s00))
    (hH00 : s00.heap = sc.heap) (hJ00 : s00.jvmHeap = ⟨objs, []⟩)
    (h01 : Jvm.runJvmRes sub 15 HashLifeAlgorithmKt_access_centeredHorizontalSubnode_prog
      (hlStepInitState [(0, .ext (.macroCell (.cellNode hnw a1 a2 a3 a4))),
        (1, .ext (.macroCell (.cellNode hne b1 b2 b3 b4)))] sc.heap ⟨objs, []⟩) =
      some (.ext (.macroCell (Algorithm.centeredHorizontalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4))), s01))
    (hH01 : s01.heap = sc.heap) (hJ01 : s01.jvmHeap = ⟨objs, []⟩)
    (h02 : Jvm.runJvmRes sub 15 HashLifeAlgorithmKt_access_centeredSubnode_prog
      (hlStepInitState [(0, .ext (.macroCell (.cellNode hne b1 b2 b3 b4)))] sc.heap ⟨objs, []⟩) =
      some (.ext (.macroCell (Algorithm.centeredSubnode (.cellNode hne b1 b2 b3 b4))), s02))
    (hH02 : s02.heap = sc.heap) (hJ02 : s02.jvmHeap = ⟨objs, []⟩)
    (h10 : Jvm.runJvmRes sub 15 HashLifeAlgorithmKt_access_centeredVerticalSubnode_prog
      (hlStepInitState [(0, .ext (.macroCell (.cellNode hnw a1 a2 a3 a4))),
        (1, .ext (.macroCell (.cellNode hsw c1 c2 c3 c4)))] sc.heap ⟨objs, []⟩) =
      some (.ext (.macroCell (Algorithm.centeredVerticalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hsw c1 c2 c3 c4))), s10))
    (hH10 : s10.heap = sc.heap) (hJ10 : s10.jvmHeap = ⟨objs, []⟩)
    (h11 : Jvm.runJvmRes sub 15 HashLifeAlgorithmKt_access_centeredSubSubnode_prog
      (hlStepInitState [(0, .ext (.macroCell (.cellNode hh
        (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4)
        (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4))))] sc.heap ⟨objs, []⟩) =
      some (.ext (.macroCell (Algorithm.centeredSubSubnode (.cellNode hh
        (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4)
        (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))), s11))
    (hH11 : s11.heap = sc.heap) (hJ11 : s11.jvmHeap = ⟨objs, []⟩)
    (h12 : Jvm.runJvmRes sub 15 HashLifeAlgorithmKt_access_centeredVerticalSubnode_prog
      (hlStepInitState [(0, .ext (.macroCell (.cellNode hne b1 b2 b3 b4))),
        (1, .ext (.macroCell (.cellNode hse d1 d2 d3 d4)))] sc.heap ⟨objs, []⟩) =
      some (.ext (.macroCell (Algorithm.centeredVerticalSubnode (.cellNode hne b1 b2 b3 b4) (.cellNode hse d1 d2 d3 d4))), s12))
    (hH12 : s12.heap = sc.heap) (hJ12 : s12.jvmHeap = ⟨objs, []⟩)
    (h20 : Jvm.runJvmRes sub 15 HashLifeAlgorithmKt_access_centeredSubnode_prog
      (hlStepInitState [(0, .ext (.macroCell (.cellNode hsw c1 c2 c3 c4)))] sc.heap ⟨objs, []⟩) =
      some (.ext (.macroCell (Algorithm.centeredSubnode (.cellNode hsw c1 c2 c3 c4))), s20))
    (hH20 : s20.heap = sc.heap) (hJ20 : s20.jvmHeap = ⟨objs, []⟩)
    (h21 : Jvm.runJvmRes sub 15 HashLifeAlgorithmKt_access_centeredHorizontalSubnode_prog
      (hlStepInitState [(0, .ext (.macroCell (.cellNode hsw c1 c2 c3 c4))),
        (1, .ext (.macroCell (.cellNode hse d1 d2 d3 d4)))] sc.heap ⟨objs, []⟩) =
      some (.ext (.macroCell (Algorithm.centeredHorizontalSubnode (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4))), s21))
    (hH21 : s21.heap = sc.heap) (hJ21 : s21.jvmHeap = ⟨objs, []⟩)
    (h22 : Jvm.runJvmRes sub 15 HashLifeAlgorithmKt_access_centeredSubnode_prog
      (hlStepInitState [(0, .ext (.macroCell (.cellNode hse d1 d2 d3 d4)))] sc.heap ⟨objs, []⟩) =
      some (.ext (.macroCell (Algorithm.centeredSubnode (.cellNode hse d1 d2 d3 d4))), s22))
    (hH22 : s22.heap = sc.heap) (hJ22 : s22.jvmHeap = ⟨objs, []⟩)
    (hstepNw : Jvm.runJvmRes sub 25 HashLifeAlgorithm_computeNextGeneration_default_prog
      (hlStepInitState [(0, .ext .algo),
        (1, .ext (.macroCell (Algorithm.makeCellNode
          (Algorithm.centeredSubnode (.cellNode hnw a1 a2 a3 a4))
          (Algorithm.centeredHorizontalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4))
          (Algorithm.centeredVerticalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hsw c1 c2 c3 c4))
          (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))))),
        (2, .i32 0), (3, .i32 1), (4, .null)] sc.heap ⟨objs, []⟩) =
      some (.ext (.macroCell (Algorithm.hashLifeStep (Algorithm.makeCellNode
          (Algorithm.centeredSubnode (.cellNode hnw a1 a2 a3 a4))
          (Algorithm.centeredHorizontalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4))
          (Algorithm.centeredVerticalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hsw c1 c2 c3 c4))
          (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))))), sNw))
    (hJNw : sNw.jvmHeap = ⟨objsNw, []⟩)
    (hstepNe : Jvm.runJvmRes sub 25 HashLifeAlgorithm_computeNextGeneration_default_prog
      (hlStepInitState [(0, .ext .algo),
        (1, .ext (.macroCell (Algorithm.makeCellNode
          (Algorithm.centeredHorizontalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4))
          (Algorithm.centeredSubnode (.cellNode hne b1 b2 b3 b4))
          (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))
          (Algorithm.centeredVerticalSubnode (.cellNode hne b1 b2 b3 b4) (.cellNode hse d1 d2 d3 d4))))),
        (2, .i32 0), (3, .i32 1), (4, .null)] sNw.heap ⟨objsNw, []⟩) =
      some (.ext (.macroCell (Algorithm.hashLifeStep (Algorithm.makeCellNode
          (Algorithm.centeredHorizontalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4))
          (Algorithm.centeredSubnode (.cellNode hne b1 b2 b3 b4))
          (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))
          (Algorithm.centeredVerticalSubnode (.cellNode hne b1 b2 b3 b4) (.cellNode hse d1 d2 d3 d4))))), sNe))
    (hJNe : sNe.jvmHeap = ⟨objsNe, []⟩)
    (hstepSw : Jvm.runJvmRes sub 25 HashLifeAlgorithm_computeNextGeneration_default_prog
      (hlStepInitState [(0, .ext .algo),
        (1, .ext (.macroCell (Algorithm.makeCellNode
          (Algorithm.centeredVerticalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hsw c1 c2 c3 c4))
          (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))
          (Algorithm.centeredSubnode (.cellNode hsw c1 c2 c3 c4))
          (Algorithm.centeredHorizontalSubnode (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4))))),
        (2, .i32 0), (3, .i32 1), (4, .null)] sNe.heap ⟨objsNe, []⟩) =
      some (.ext (.macroCell (Algorithm.hashLifeStep (Algorithm.makeCellNode
          (Algorithm.centeredVerticalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hsw c1 c2 c3 c4))
          (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))
          (Algorithm.centeredSubnode (.cellNode hsw c1 c2 c3 c4))
          (Algorithm.centeredHorizontalSubnode (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4))))), sSw))
    (hJSw : sSw.jvmHeap = ⟨objsSw, []⟩)
    (hstepSe : Jvm.runJvmRes sub 25 HashLifeAlgorithm_computeNextGeneration_default_prog
      (hlStepInitState [(0, .ext .algo),
        (1, .ext (.macroCell (Algorithm.makeCellNode
          (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))
          (Algorithm.centeredVerticalSubnode (.cellNode hne b1 b2 b3 b4) (.cellNode hse d1 d2 d3 d4))
          (Algorithm.centeredHorizontalSubnode (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4))
          (Algorithm.centeredSubnode (.cellNode hse d1 d2 d3 d4))))),
        (2, .i32 0), (3, .i32 1), (4, .null)] sSw.heap ⟨objsSw, []⟩) =
      some (.ext (.macroCell (Algorithm.hashLifeStep (Algorithm.makeCellNode
          (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))
          (Algorithm.centeredVerticalSubnode (.cellNode hne b1 b2 b3 b4) (.cellNode hse d1 d2 d3 d4))
          (Algorithm.centeredHorizontalSubnode (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4))
          (Algorithm.centeredSubnode (.cellNode hse d1 d2 d3 d4))))), sSe))
    (hJSe : sSe.jvmHeap = ⟨objsSe, []⟩)
    (hfin : Jvm.runJvmRes sub 25 HashLifeAlgorithm_makeCanonical_default_prog
      (hlStepInitState [(0, .ext .algo),
        (1, .ext (.macroCell (Algorithm.makeCellNode
          (Algorithm.hashLifeStep (Algorithm.makeCellNode
            (Algorithm.centeredSubnode (.cellNode hnw a1 a2 a3 a4))
            (Algorithm.centeredHorizontalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4))
            (Algorithm.centeredVerticalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hsw c1 c2 c3 c4))
            (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))))
          (Algorithm.hashLifeStep (Algorithm.makeCellNode
            (Algorithm.centeredHorizontalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4))
            (Algorithm.centeredSubnode (.cellNode hne b1 b2 b3 b4))
            (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))
            (Algorithm.centeredVerticalSubnode (.cellNode hne b1 b2 b3 b4) (.cellNode hse d1 d2 d3 d4))))
          (Algorithm.hashLifeStep (Algorithm.makeCellNode
            (Algorithm.centeredVerticalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hsw c1 c2 c3 c4))
            (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))
            (Algorithm.centeredSubnode (.cellNode hsw c1 c2 c3 c4))
            (Algorithm.centeredHorizontalSubnode (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4))))
          (Algorithm.hashLifeStep (Algorithm.makeCellNode
            (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))
            (Algorithm.centeredVerticalSubnode (.cellNode hne b1 b2 b3 b4) (.cellNode hse d1 d2 d3 d4))
            (Algorithm.centeredHorizontalSubnode (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4))
            (Algorithm.centeredSubnode (.cellNode hse d1 d2 d3 d4))))))),
        (2, .i32 0), (3, .i32 1), (4, .null)] sSe.heap ⟨objsSe, []⟩) =
      some (.ext (.macroCell (Algorithm.makeCellNode
          (Algorithm.hashLifeStep (Algorithm.makeCellNode
            (Algorithm.centeredSubnode (.cellNode hnw a1 a2 a3 a4))
            (Algorithm.centeredHorizontalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4))
            (Algorithm.centeredVerticalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hsw c1 c2 c3 c4))
            (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))))
          (Algorithm.hashLifeStep (Algorithm.makeCellNode
            (Algorithm.centeredHorizontalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4))
            (Algorithm.centeredSubnode (.cellNode hne b1 b2 b3 b4))
            (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))
            (Algorithm.centeredVerticalSubnode (.cellNode hne b1 b2 b3 b4) (.cellNode hse d1 d2 d3 d4))))
          (Algorithm.hashLifeStep (Algorithm.makeCellNode
            (Algorithm.centeredVerticalSubnode (.cellNode hnw a1 a2 a3 a4) (.cellNode hsw c1 c2 c3 c4))
            (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))
            (Algorithm.centeredSubnode (.cellNode hsw c1 c2 c3 c4))
            (Algorithm.centeredHorizontalSubnode (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4))))
          (Algorithm.hashLifeStep (Algorithm.makeCellNode
            (Algorithm.centeredSubSubnode (.cellNode hh (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4) (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)))
            (Algorithm.centeredVerticalSubnode (.cellNode hne b1 b2 b3 b4) (.cellNode hse d1 d2 d3 d4))
            (Algorithm.centeredHorizontalSubnode (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4))
            (Algorithm.centeredSubnode (.cellNode hse d1 d2 d3 d4)))))), sFin)) :
    let nwN : Algorithm.MacroCell := .cellNode hnw a1 a2 a3 a4
    let neN : Algorithm.MacroCell := .cellNode hne b1 b2 b3 b4
    let swN : Algorithm.MacroCell := .cellNode hsw c1 c2 c3 c4
    let seN : Algorithm.MacroCell := .cellNode hse d1 d2 d3 d4
    let mN : Algorithm.MacroCell := .cellNode hh nwN neN swN seN
    let res : Algorithm.MacroCell := Algorithm.makeCellNode
      (Algorithm.hashLifeStep (Algorithm.makeCellNode (Algorithm.centeredSubnode nwN)
          (Algorithm.centeredHorizontalSubnode nwN neN) (Algorithm.centeredVerticalSubnode nwN swN)
          (Algorithm.centeredSubSubnode mN)))
      (Algorithm.hashLifeStep (Algorithm.makeCellNode (Algorithm.centeredHorizontalSubnode nwN neN)
          (Algorithm.centeredSubnode neN) (Algorithm.centeredSubSubnode mN)
          (Algorithm.centeredVerticalSubnode neN seN)))
      (Algorithm.hashLifeStep (Algorithm.makeCellNode (Algorithm.centeredVerticalSubnode nwN swN)
          (Algorithm.centeredSubSubnode mN) (Algorithm.centeredSubnode swN)
          (Algorithm.centeredHorizontalSubnode swN seN)))
      (Algorithm.hashLifeStep (Algorithm.makeCellNode (Algorithm.centeredSubSubnode mN)
          (Algorithm.centeredVerticalSubnode neN seN) (Algorithm.centeredHorizontalSubnode swN seN)
          (Algorithm.centeredSubnode seN)))
    ∃ endSt,
      Jvm.runJvmResWithHandlers (hlStepHooksOf sub) HashLifeAlgorithm_computeNextGeneration_1_handlers (fun _ _ => none)
        960 HashLifeAlgorithm_computeNextGeneration_1_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell mN)), (2, .i32 0)] hp ⟨objs, []⟩) =
        some (.returned (.ext (.macroCell res)), endSt) ∧
      endSt.heap.caches = sFin.heap.caches ∧ endSt.jvmHeap = sFin.jvmHeap := by
  dsimp only
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
    rw [hls_runFastH_invokestatic (hls_call_makeCanonical_default_2 hcan), hJcan]
    hls_step
    rw [hls_runFastH_if_icmpne_taken hlevNe5]; hls_step
    rw [hls_runFastH_invokestatic (hls_call_access_centeredSubnode h00), hH00, hJ00]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_access_centeredHorizontal h01), hH01, hJ01]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_access_centeredSubnode h02), hH02, hJ02]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_access_centeredVertical h10), hH10, hJ10]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_access_centeredSubSubnode h11), hH11, hJ11]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_access_centeredVertical h12), hH12, hJ12]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_access_centeredSubnode h20), hH20, hJ20]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_access_centeredHorizontal h21), hH21, hJ21]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_access_centeredSubnode h22), hH22, hJ22]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_computeNextGen_cell_default hstepNw), hJNw]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_computeNextGen_cell_default hstepNe), hJNe]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_computeNextGen_cell_default hstepSw), hJSw]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_computeNextGen_cell_default hstepSe), hJSe]
    hls_step
    rw [hls_runFastH_invokestatic (hls_call_makeCanonical_default hfin)]
    hls_step
  · rfl
  · rfl

theorem hlStep_computeNextGeneration_cell_sound : ∀ (d : Nat), 5 ≤ d → d ≤ 30 →
    ∀ (recDepth : Nat), 10 * d + 12 ≤ recDepth →
    ∀ (m : Algorithm.MacroCell), Algorithm.WFd m d → Algorithm.HashOK m →
    ∀ (useCache : Bool) (hp : HlStepHeap), hp.caches.Sound →
    ∀ (jh : Jvm.JvmHeap HlStepExt), jh.statics = [] →
    ∃ endSt,
      Jvm.runJvmResWithHandlers (hlStepHooks recDepth) HashLifeAlgorithm_computeNextGeneration_1_handlers (fun _ _ => none)
        960 HashLifeAlgorithm_computeNextGeneration_1_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)),
          (2, .i32 (if useCache then 1 else 0))] hp jh) =
        some (.returned (.ext (.macroCell (Algorithm.hashLifeStep m))), endSt) ∧
      endSt.heap.caches.Sound ∧
      HlHeapExtends jh endSt.jvmHeap := by
  intro d
  induction d with
  | zero => intro h5; omega
  | succ k ih =>
    intro h5 h30 recDepth hrec m hwf hok useCache hp hsound jh hstat
    obtain ⟨objs, rfl⟩ : ∃ objs, jh = ⟨objs, []⟩ := ⟨jh.objects, by cases jh; simp_all⟩
    have hmakeCanDef2 : ∀ (rd : Nat), 6 * (k + 1) + 9 ≤ rd →
        ∀ (hp' : HlStepHeap), hp'.caches.Sound →
        ∀ (os : Array (Jvm.HeapObj HlStepExt)),
        ∃ sc, Jvm.runJvmRes (hlStepHooks rd) 25 HashLifeAlgorithm_makeCanonical_default_2_prog
          (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)), (2, .i32 0), (3, .i32 1), (4, .null)] hp' ⟨os, []⟩) =
          some (.ext (.macroCell m), sc) ∧ sc.heap.caches.Sound ∧ sc.jvmHeap = ⟨os, []⟩ := by
      intro rd hrd hp' hs' os
      obtain ⟨r', rfl⟩ : ∃ r', rd = r' + 1 := ⟨rd - 1, by omega⟩
      cases m with
      | level4Node _ _ _ _ _ => cases hwf; omega
      | cellNode hh nw ne sw se =>
        obtain ⟨s1, hrun1, hS1, hJ1⟩ :=
          (hlStep_makeCanonical_sound (k + 1) (by omega) h30 r' (by omega) (.cellNode hh nw ne sw se) hwf hok hp' hs' ⟨os, []⟩ rfl).2
            hh nw ne sw se rfl true (fun h => by cases h)
        simp only [↓reduceIte] at hrun1
        change ∃ sc, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks r')) 25 _ _ = _ ∧ _ ∧ _
        generalize hlStepHooks r' = sub at hrun1 ⊢
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · hls_norm; jvm_to_fast; hls_step
          rw [hls_runFast_invokespecial (hls_call_makeCanonical_2 hrun1)]
          hls_step
        · exact hS1
        · exact hJ1
    have hmakeCanDef0 : ∀ (rd : Nat), 6 * k + 9 ≤ rd →
        ∀ (q : Algorithm.MacroCell), Algorithm.WFd q k → Algorithm.HashOK q →
        ∀ (hp' : HlStepHeap), hp'.caches.Sound →
        ∀ (os : Array (Jvm.HeapObj HlStepExt)),
        ∃ sc, Jvm.runJvmRes (hlStepHooks rd) 25 HashLifeAlgorithm_makeCanonical_default_prog
          (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell q)), (2, .i32 0), (3, .i32 1), (4, .null)] hp' ⟨os, []⟩) =
          some (.ext (.macroCell q), sc) ∧ sc.heap.caches.Sound ∧ sc.jvmHeap = ⟨os, []⟩ := by
      intro rd hrd q hqwf hqok hp' hs' os
      obtain ⟨r', rfl⟩ : ∃ r', rd = r' + 1 := ⟨rd - 1, by omega⟩
      obtain ⟨s1, hrun1, hS1, hJ1⟩ :=
        (hlStep_makeCanonical_sound k (by omega) (by omega) r' (by omega) q hqwf hqok hp' hs' ⟨os, []⟩ rfl).1
      change ∃ sc, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks r')) 25 _ _ = _ ∧ _ ∧ _
      generalize hlStepHooks r' = sub at hrun1 ⊢
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · hls_norm; jvm_to_fast; hls_step
        rw [hls_runFast_invokespecial (hls_call_makeCanonical_0 hrun1)]
        hls_step
      · exact hS1
      · exact hJ1
    have hnocache : ∀ (rd : Nat), 10 * (k + 1) + 10 ≤ rd →
        ∀ (hp' : HlStepHeap), hp'.caches.Sound →
        ∀ (os : Array (Jvm.HeapObj HlStepExt)),
        ∃ endSt,
          Jvm.runJvmResWithHandlers (hlStepHooks rd) HashLifeAlgorithm_computeNextGeneration_1_handlers (fun _ _ => none)
            960 HashLifeAlgorithm_computeNextGeneration_1_prog
            (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)), (2, .i32 0)] hp' ⟨os, []⟩) =
            some (.returned (.ext (.macroCell (Algorithm.hashLifeStep m))), endSt) ∧
          endSt.heap.caches.Sound ∧
          HlHeapExtends ⟨os, []⟩ endSt.jvmHeap := by
      intro rd hrd hp' hs' os
      obtain ⟨r, rfl⟩ : ∃ r, rd = r + 1 := ⟨rd - 1, by omega⟩
      obtain ⟨sc, hcan, hSc, hJcan⟩ := hmakeCanDef2 r (by omega) hp' hs' os
      have hlevM : m.level = (k + 1).toUInt32 := Algorithm.level_eq_of_WFd hwf (by omega)
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      by_cases hk4 : k' = 3
      · subst hk4
        -- Depth 5: all 4 children are Level4Nodes
        cases m with
        | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at hwf; omega
        | cellNode hh nw ne sw se =>
          have ⟨_, h1, h2, h3, h4⟩ := hwf
          cases nw with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h1; omega | level4Node h1' nw1 ne1 sw1 se1 =>
          cases ne with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h2; omega | level4Node h2' nw2 ne2 sw2 se2 =>
          cases sw with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h3; omega | level4Node h3' nw3 ne3 sw3 se3 =>
          cases se with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h4; omega | level4Node h4' nw4 ne4 sw4 se4 =>
          let m5 : Algorithm.MacroCell :=
            .cellNode hh (.level4Node h1' nw1 ne1 sw1 se1) (.level4Node h2' nw2 ne2 sw2 se2)
                         (.level4Node h3' nw3 ne3 sw3 se3) (.level4Node h4' nw4 ne4 sw4 se4)
          have hstepEq : Algorithm.hashLifeStep m5 =
              Algorithm.makeLevel4Node
                (Algorithm.stepLevel4Node (Algorithm.stepQuadrants m5).nw)
                (Algorithm.stepLevel4Node (Algorithm.stepQuadrants m5).ne)
                (Algorithm.stepLevel4Node (Algorithm.stepQuadrants m5).sw)
                (Algorithm.stepLevel4Node (Algorithm.stepQuadrants m5).se) := by
            rw [Algorithm.hashLifeStep_eq_aux_of_WFd hwf]; rfl
          obtain ⟨sMid, hmid, hHmid, hJmid⟩ :=
            hlStep_access_centeredSubnode_sound r (by omega) hwf (by omega) sc.heap os
          have hmidNode : Algorithm.centeredSubnode m5 = Algorithm.makeLevel4Node se1 sw2 ne3 nw4 := rfl
          rw [hmidNode] at hmid
          let q := Algorithm.stepQuadrants m5
          obtain ⟨sNw, hstepNw, hSNw, hENw⟩ :=
            hlStep_computeNextGeneration_l4_default_sound r (by omega) _ _ _ _ _ sMid.heap (hHmid ▸ hSc) ⟨os, []⟩ rfl
          obtain ⟨objsNw, hJNw⟩ : ∃ objsNw, sNw.jvmHeap = ⟨objsNw, []⟩ :=
            ⟨sNw.jvmHeap.objects, by cases hs : sNw.jvmHeap with | mk o st => rw [hs] at hENw; cases hENw.2; rfl⟩
          obtain ⟨sNe, hstepNe, hSNe, hENe⟩ :=
            hlStep_computeNextGeneration_l4_default_sound r (by omega) _ _ _ _ _ sNw.heap hSNw ⟨objsNw, []⟩ rfl
          obtain ⟨objsNe, hJNe⟩ : ∃ objsNe, sNe.jvmHeap = ⟨objsNe, []⟩ :=
            ⟨sNe.jvmHeap.objects, by cases hs : sNe.jvmHeap with | mk o st => rw [hs] at hENe; cases hENe.2; rfl⟩
          obtain ⟨sSw, hstepSw, hSSw, hESw⟩ :=
            hlStep_computeNextGeneration_l4_default_sound r (by omega) _ _ _ _ _ sNe.heap hSNe ⟨objsNe, []⟩ rfl
          obtain ⟨objsSw, hJSw⟩ : ∃ objsSw, sSw.jvmHeap = ⟨objsSw, []⟩ :=
            ⟨sSw.jvmHeap.objects, by cases hs : sSw.jvmHeap with | mk o st => rw [hs] at hESw; cases hESw.2; rfl⟩
          obtain ⟨sSe, hstepSe, hSSe, hESe⟩ :=
            hlStep_computeNextGeneration_l4_default_sound r (by omega) _ _ _ _ _ sSw.heap hSSw ⟨objsSw, []⟩ rfl
          obtain ⟨objsSe, hJSe⟩ : ∃ objsSe, sSe.jvmHeap = ⟨objsSe, []⟩ :=
            ⟨sSe.jvmHeap.objects, by cases hs : sSe.jvmHeap with | mk o st => rw [hs] at hESe; cases hESe.2; rfl⟩
          let res5 := Algorithm.makeLevel4Node
            (Algorithm.stepLevel4Node q.nw) (Algorithm.stepLevel4Node q.ne)
            (Algorithm.stepLevel4Node q.sw) (Algorithm.stepLevel4Node q.se)
          obtain ⟨sFin, hfin, hSFin, hJFin⟩ := hmakeCanDef0 r (by omega) res5
            (Algorithm.WFd_makeLevel4Node _ _ _ _) (Algorithm.HashOK_makeLevel4Node _ _ _ _) sSe.heap hSSe objsSe
          obtain ⟨endSt, hrun, hC, hJ⟩ := hlStep_computeNextGen_cell_level5_nocache (sub := hlStepHooks r)
            (hcan := hcan) (hJcan := hJcan) (hmid := hmid) (hJmid := hJmid)
            (hstepNw := hstepNw) (hJNw := hJNw) (hstepNe := hstepNe) (hJNe := hJNe)
            (hstepSw := hstepSw) (hJSw := hJSw) (hstepSe := hstepSe) (hJSe := hJSe) (hfin := hfin)
          refine ⟨endSt, ?_, ?_, ?_⟩
          · rw [hstepEq]; exact hrun
          · rw [hC]; exact hSFin
          · rw [hJ, hJFin]
            exact (hJNw ▸ hENw).trans ((hJNe ▸ hENe).trans ((hJSw ▸ hESw).trans (hJSe ▸ hESe)))
      · -- Depth ≥ 6: all 4 children are CellNodes of depth k = k' + 1 ≥ 5
        have hk5 : 5 ≤ k' + 1 := by omega
        cases m with
        | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at hwf; omega
        | cellNode hh nw ne sw se =>
          have ⟨_, h1, h2, h3, h4⟩ := hwf
          cases nw with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h1; omega | cellNode hnw a1 a2 a3 a4 =>
          cases ne with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h2; omega | cellNode hne b1 b2 b3 b4 =>
          cases sw with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h3; omega | cellNode hsw c1 c2 c3 c4 =>
          cases se with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h4; omega | cellNode hse d1 d2 d3 d4 =>
          let nwN := Algorithm.MacroCell.cellNode hnw a1 a2 a3 a4
          let neN := Algorithm.MacroCell.cellNode hne b1 b2 b3 b4
          let swN := Algorithm.MacroCell.cellNode hsw c1 c2 c3 c4
          let seN := Algorithm.MacroCell.cellNode hse d1 d2 d3 d4
          let mN := Algorithm.MacroCell.cellNode hh nwN neN swN seN
          have hlevNe5 : (mN.level == 5) = false := by
            rw [hlevM]
            apply beq_false_of_ne
            intro heq
            have htn := congrArg UInt32.toNat heq
            rw [UInt32.toNat_ofNat_of_lt' (by change k' + 1 + 1 < 4294967296; omega)] at htn
            change k' + 1 + 1 = 5 at htn; omega
          have hsubDef : ∀ (q : Algorithm.MacroCell), Algorithm.WFd q (k' + 1) → Algorithm.HashOK q →
              ∀ (qHp : HlStepHeap), qHp.caches.Sound →
              ∀ (qOs : Array (Jvm.HeapObj HlStepExt)),
              ∃ sq, Jvm.runJvmRes (hlStepHooks r) 25 HashLifeAlgorithm_computeNextGeneration_default_prog
                (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell q)), (2, .i32 0), (3, .i32 1), (4, .null)] qHp ⟨qOs, []⟩) =
                some (.ext (.macroCell (Algorithm.hashLifeStep q)), sq) ∧
                sq.heap.caches.Sound ∧ HlHeapExtends ⟨qOs, []⟩ sq.jvmHeap := by
            intro q hqwf hqok qHp qS qOs
            obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 1 := ⟨r - 1, by omega⟩
            obtain ⟨s1, hr1, hS1, hE1⟩ := ih hk5 (by omega) r0 (by omega) q hqwf hqok true qHp qS ⟨qOs, []⟩ rfl
            simp only [↓reduceIte] at hr1
            change ∃ sq, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks r0)) 25 _ _ = _ ∧ _ ∧ _
            generalize hlStepHooks r0 = sub0 at hr1 ⊢
            apply Exists.intro; refine ⟨?_, ?_, ?_⟩
            · hls_norm; jvm_to_fast; hls_step
              rw [hls_runFast_invokespecial (hls_call_computeNextGen_cell hr1)]
              hls_step
            · exact hS1
            · exact hE1
          obtain ⟨s00, h00, hH00, hJ00⟩ := hlStep_access_centeredSubnode_sound r (by omega) h1 (by omega) sc.heap os
          obtain ⟨s01, h01, hH01, hJ01⟩ := hlStep_access_centeredHorizontal_sound r (by omega) h1 h2 (by omega) sc.heap os
          obtain ⟨s02, h02, hH02, hJ02⟩ := hlStep_access_centeredSubnode_sound r (by omega) h2 (by omega) sc.heap os
          obtain ⟨s10, h10, hH10, hJ10⟩ := hlStep_access_centeredVertical_sound r (by omega) h1 h3 (by omega) sc.heap os
          obtain ⟨s11, h11, hH11, hJ11⟩ := hlStep_access_centeredSubSubnode_sound r (by omega) hwf (by omega) (by omega) sc.heap os
          obtain ⟨s12, h12, hH12, hJ12⟩ := hlStep_access_centeredVertical_sound r (by omega) h2 h4 (by omega) sc.heap os
          obtain ⟨s20, h20, hH20, hJ20⟩ := hlStep_access_centeredSubnode_sound r (by omega) h3 (by omega) sc.heap os
          obtain ⟨s21, h21, hH21, hJ21⟩ := hlStep_access_centeredHorizontal_sound r (by omega) h3 h4 (by omega) sc.heap os
          obtain ⟨s22, h22, hH22, hJ22⟩ := hlStep_access_centeredSubnode_sound r (by omega) h4 (by omega) sc.heap os
          have hw00 : Algorithm.WFd (Algorithm.centeredSubnode nwN) k' := (Algorithm.centeredSubnode_spec h1 (by omega) (by omega)).1
          have hw01 : Algorithm.WFd (Algorithm.centeredHorizontalSubnode nwN neN) k' := (Algorithm.centeredHorizontalSubnode_spec h1 h2 (by omega) (by omega)).1
          have hw02 : Algorithm.WFd (Algorithm.centeredSubnode neN) k' := (Algorithm.centeredSubnode_spec h2 (by omega) (by omega)).1
          have hw10 : Algorithm.WFd (Algorithm.centeredVerticalSubnode nwN swN) k' := (Algorithm.centeredVerticalSubnode_spec h1 h3 (by omega) (by omega)).1
          have hw11 : Algorithm.WFd (Algorithm.centeredSubSubnode mN) k' :=
            (Algorithm.centeredSubnode_spec (Algorithm.centeredSubnode_spec hwf (by omega) (by omega)).1 (by omega) (by omega)).1
          have hw12 : Algorithm.WFd (Algorithm.centeredVerticalSubnode neN seN) k' := (Algorithm.centeredVerticalSubnode_spec h2 h4 (by omega) (by omega)).1
          have hw20 : Algorithm.WFd (Algorithm.centeredSubnode swN) k' := (Algorithm.centeredSubnode_spec h3 (by omega) (by omega)).1
          have hw21 : Algorithm.WFd (Algorithm.centeredHorizontalSubnode swN seN) k' := (Algorithm.centeredHorizontalSubnode_spec h3 h4 (by omega) (by omega)).1
          have hw22 : Algorithm.WFd (Algorithm.centeredSubnode seN) k' := (Algorithm.centeredSubnode_spec h4 (by omega) (by omega)).1
          let qNw := Algorithm.makeCellNode (Algorithm.centeredSubnode nwN) (Algorithm.centeredHorizontalSubnode nwN neN)
            (Algorithm.centeredVerticalSubnode nwN swN) (Algorithm.centeredSubSubnode mN)
          let qNe := Algorithm.makeCellNode (Algorithm.centeredHorizontalSubnode nwN neN) (Algorithm.centeredSubnode neN)
            (Algorithm.centeredSubSubnode mN) (Algorithm.centeredVerticalSubnode neN seN)
          let qSw := Algorithm.makeCellNode (Algorithm.centeredVerticalSubnode nwN swN) (Algorithm.centeredSubSubnode mN)
            (Algorithm.centeredSubnode swN) (Algorithm.centeredHorizontalSubnode swN seN)
          let qSe := Algorithm.makeCellNode (Algorithm.centeredSubSubnode mN) (Algorithm.centeredVerticalSubnode neN seN)
            (Algorithm.centeredHorizontalSubnode swN seN) (Algorithm.centeredSubnode seN)
          have hwfQnw : Algorithm.WFd qNw (k' + 1) := Algorithm.WFd_makeCellNode hw00 hw01 hw10 hw11
          have hwfQne : Algorithm.WFd qNe (k' + 1) := Algorithm.WFd_makeCellNode hw01 hw02 hw11 hw12
          have hwfQsw : Algorithm.WFd qSw (k' + 1) := Algorithm.WFd_makeCellNode hw10 hw11 hw20 hw21
          have hwfQse : Algorithm.WFd qSe (k' + 1) := Algorithm.WFd_makeCellNode hw11 hw12 hw21 hw22
          have hokQ := Algorithm.HashOK_stepQuadrants hwf (by omega) (by omega) hok
          have hokQnw : Algorithm.HashOK qNw := hokQ.1
          have hokQne : Algorithm.HashOK qNe := hokQ.2.1
          have hokQsw : Algorithm.HashOK qSw := hokQ.2.2.1
          have hokQse : Algorithm.HashOK qSe := hokQ.2.2.2
          obtain ⟨sNw, hstepNw, hSNw, hENw⟩ := hsubDef qNw hwfQnw hokQnw sc.heap hSc os
          obtain ⟨objsNw, hJNw⟩ : ∃ objsNw, sNw.jvmHeap = ⟨objsNw, []⟩ :=
            ⟨sNw.jvmHeap.objects, by cases hs : sNw.jvmHeap with | mk o st => rw [hs] at hENw; cases hENw.2; rfl⟩
          obtain ⟨sNe, hstepNe, hSNe, hENe⟩ := hsubDef qNe hwfQne hokQne sNw.heap hSNw objsNw
          obtain ⟨objsNe, hJNe⟩ : ∃ objsNe, sNe.jvmHeap = ⟨objsNe, []⟩ :=
            ⟨sNe.jvmHeap.objects, by cases hs : sNe.jvmHeap with | mk o st => rw [hs] at hENe; cases hENe.2; rfl⟩
          obtain ⟨sSw, hstepSw, hSSw, hESw⟩ := hsubDef qSw hwfQsw hokQsw sNe.heap hSNe objsNe
          obtain ⟨objsSw, hJSw⟩ : ∃ objsSw, sSw.jvmHeap = ⟨objsSw, []⟩ :=
            ⟨sSw.jvmHeap.objects, by cases hs : sSw.jvmHeap with | mk o st => rw [hs] at hESw; cases hESw.2; rfl⟩
          obtain ⟨sSe, hstepSe, hSSe, hESe⟩ := hsubDef qSe hwfQse hokQse sSw.heap hSSw objsSw
          obtain ⟨objsSe, hJSe⟩ : ∃ objsSe, sSe.jvmHeap = ⟨objsSe, []⟩ :=
            ⟨sSe.jvmHeap.objects, by cases hs : sSe.jvmHeap with | mk o st => rw [hs] at hESe; cases hESe.2; rfl⟩
          have hstepEq : Algorithm.hashLifeStep mN =
              Algorithm.makeCellNode (Algorithm.hashLifeStep qNw) (Algorithm.hashLifeStep qNe)
                (Algorithm.hashLifeStep qSw) (Algorithm.hashLifeStep qSe) := by
            rw [Algorithm.hashLifeStep_eq_aux_of_WFd hwf, Algorithm.hashLifeStep_eq_aux_of_WFd hwfQnw,
                Algorithm.hashLifeStep_eq_aux_of_WFd hwfQne, Algorithm.hashLifeStep_eq_aux_of_WFd hwfQsw,
                Algorithm.hashLifeStep_eq_aux_of_WFd hwfQse]
            rfl
          have hwfRes : Algorithm.WFd (Algorithm.hashLifeStep mN) (k' + 1) := by
            rw [Algorithm.hashLifeStep_eq_aux_of_WFd hwf]
            exact (Algorithm.hashLifeStepRecursiveAux_spec (k' + 1 + 1) hwf (by omega) (by omega) (by omega)).1
          have hokRes : Algorithm.HashOK (Algorithm.hashLifeStep mN) :=
            Algorithm.HashOK_hashLifeStep mN
          obtain ⟨sFin, hfin, hSFin, hJFin⟩ := hmakeCanDef0 r (by omega) (Algorithm.hashLifeStep mN) hwfRes hokRes sSe.heap hSSe objsSe
          rw [hstepEq] at hfin
          obtain ⟨endSt, hrun, hC, hJ⟩ := hlStep_computeNextGen_cell_gt5_nocache (sub := hlStepHooks r)
            (hlevNe5 := hlevNe5) (hcan := hcan) (hJcan := hJcan)
            (h00 := h00) (hH00 := hH00) (hJ00 := hJ00) (h01 := h01) (hH01 := hH01) (hJ01 := hJ01)
            (h02 := h02) (hH02 := hH02) (hJ02 := hJ02) (h10 := h10) (hH10 := hH10) (hJ10 := hJ10)
            (h11 := h11) (hH11 := hH11) (hJ11 := hJ11) (h12 := h12) (hH12 := hH12) (hJ12 := hJ12)
            (h20 := h20) (hH20 := hH20) (hJ20 := hJ20) (h21 := h21) (hH21 := hH21) (hJ21 := hJ21)
            (h22 := h22) (hH22 := hH22) (hJ22 := hJ22)
            (hstepNw := hstepNw) (hJNw := hJNw) (hstepNe := hstepNe) (hJNe := hJNe)
            (hstepSw := hstepSw) (hJSw := hJSw) (hstepSe := hstepSe) (hJSe := hJSe) (hfin := hfin)
          refine ⟨endSt, ?_, ?_, ?_⟩
          · rw [hstepEq]; exact hrun
          · rw [hC]; exact hSFin
          · rw [hJ, hJFin]
            exact (hJNw ▸ hENw).trans ((hJNe ▸ hENe).trans ((hJSw ▸ hESw).trans (hJSe ▸ hESe)))
    cases useCache with
    | false => exact hnocache recDepth (by omega) hp hsound objs
    | true =>
      obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 2 := ⟨recDepth - 2, by omega⟩
      obtain ⟨sc, hcan, hSc, hJcan⟩ := hmakeCanDef2 (r + 1) (by omega) hp hsound objs
      have haccMap : ∃ sm,
          Jvm.runJvmRes (hlStepHooks (r + 1)) 10 HashLifeAlgorithm_access_getCellNodeMap_p_prog
            (hlStepInitState [(0, .ext .algo)] sc.heap ⟨objs, []⟩) =
            some (.ext (.cache "cellStep"), sm) ∧
          sm.heap = sc.heap ∧ sm.jvmHeap = ⟨objs, []⟩ := by
        change ∃ sm, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks r)) 10 _ _ = _ ∧ _ ∧ _
        generalize hlStepHooks r = sub0
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · hls_norm; jvm_to_fast; hls_step
        · rfl
        · rfl
      obtain ⟨sm, hsmEq, hsmHp, hsmJh⟩ := haccMap
      cases hlook : hlsAssocLookup sc.heap.caches.cellStep m with
      | some v =>
        have hv : v = Algorithm.hashLifeStep m := hls_assocLookup_sound hSc.cellStep hlook
        subst hv
        change ∃ endSt, Jvm.runJvmResWithHandlers (hlStepHooksOf (hlStepHooks (r + 1))) _ _ 960 _ _ = _ ∧ _ ∧ _
        generalize hlStepHooks (r + 1) = sub at hcan hsmEq ⊢
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · hls_norm; jvm_to_fast; hls_step
          rw [hls_runFastH_invokestatic (hls_call_makeCanonical_default_2 hcan), hJcan]
          hls_step
          rw [hls_runFastH_invokestatic (hls_call_access_getCellNodeMap_p hsmEq), hsmHp, hsmJh]
          hls_step
          rw [hls_runFastH_invokevirtual (hls_cache_cellStep_hit hlook)]
          hls_step
        · exact hSc
        · exact HlHeapExtends.refl _
      | none =>
        obtain ⟨sf, hsfEq, hsfS, hsfE⟩ := hnocache r (by omega) sc.heap hSc objs
        have hlam : ∃ sl,
            Jvm.runJvmRes (hlStepHooks (r + 1)) 960 HashLifeAlgorithm_cellNodeMap_lambda_0_prog
              (hlStepInitState [(0, .ext .algo), (1, .ext (.wrapper m))] sc.heap ⟨objs, []⟩) =
              some (.ext (.macroCell (Algorithm.hashLifeStep m)), sl) ∧
            sl.heap = sf.heap ∧ sl.jvmHeap = sf.jvmHeap := by
          have hcellM : ∃ hh' a b c d', m = .cellNode hh' a b c d' := by
            cases m with
            | level4Node _ _ _ _ _ => cases hwf; omega
            | cellNode hh' a b c d' => exact ⟨hh', a, b, c, d', rfl⟩
          obtain ⟨hh', a, b, c, d', hmEq⟩ := hcellM
          subst hmEq
          change ∃ sl, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks r)) 960 _ _ = _ ∧ _ ∧ _
          generalize hlStepHooks r = sub0 at hsfEq ⊢
          apply Exists.intro; refine ⟨?_, ?_, ?_⟩
          · hls_norm; jvm_to_fast; hls_step
            rw [hls_runFast_invokespecial (hls_call_computeNextGen_cell hsfEq)]
            hls_step
          · rfl
          · rfl
        obtain ⟨sl, hslEq, hslHp, hslJh⟩ := hlam
        change ∃ endSt, Jvm.runJvmResWithHandlers (hlStepHooksOf (hlStepHooks (r + 1))) _ _ 960 _ _ = _ ∧ _ ∧ _
        generalize hlStepHooks (r + 1) = sub at hcan hsmEq hslEq ⊢
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · hls_norm; jvm_to_fast; hls_step
          rw [hls_runFastH_invokestatic (hls_call_makeCanonical_default_2 hcan), hJcan]
          hls_step
          rw [hls_runFastH_invokestatic (hls_call_access_getCellNodeMap_p hsmEq), hsmHp, hsmJh]
          hls_step
          rw [hls_runFastH_invokevirtual (hls_cache_cellStep_miss hlook hslEq)]
          hls_step
        · simp only [hslHp]
          exact ⟨hsfS.canonCell, hsfS.canonL4, fun p hp'' => by
            rcases List.mem_cons.mp hp'' with rfl | hmem
            · rfl
            · exact hsfS.cellStep p hmem, hsfS.l4Step, hsfS.leafStep⟩
        · rw [hslJh]; exact hsfE

private theorem hlStep_computeNextGenerationImpl_at2_ready_sound (recDepth : Nat) {d : Nat}
    (h5 : 5 ≤ d) (h30 : d ≤ 30) (hrec : 10 * d + 14 ≤ recDepth)
    (ox oy : Int32) (m : Algorithm.MacroCell) (hwf : Algorithm.WFd m d) (hok : Algorithm.HashOK m)
    (hnoExp : Algorithm.needToExpand m = false)
    (hp : HlStepHeap) (hsound : hp.caches.Sound)
    (jh : Jvm.JvmHeap HlStepExt) (hstat : jh.statics = [])
    (csAddr : Nat)
    (hoff : jh.readField? (.heapRef csAddr) "offset" = some (.i64 (hlsPackCoord32 ox oy)))
    (hmc : jh.readField? (.heapRef csAddr) "macroCell" = some (.ext (.macroCell m)))
    (fuel : Nat) (hfuel : 80 ≤ fuel) (locs : Nat → HlStepVal)
    (hloc1 : locs 1 = .heapRef csAddr) (hloc2 : locs 2 = .ext .algo) :
    ∃ outAddr endSt,
      Jvm.runJvmResFast (hlStepHooks recDepth) fuel HashLifeAlgorithm_computeNextGenerationImpl_prog
        2 (HashLifeAlgorithm_computeNextGenerationImpl_prog.drop 2)
        ⟨2, [], locs, jh, hp⟩ =
        some (.heapRef outAddr, endSt) ∧
      endSt.heap.caches.Sound ∧
      HlHeapExtends jh endSt.jvmHeap ∧
      endSt.jvmHeap.readField? (.heapRef outAddr) "offset" =
        some (.i64 (hlsPackCoord32 (ox + Algorithm.stepOffsetDeltaUInt d.toUInt32)
                                   (oy + Algorithm.stepOffsetDeltaUInt d.toUInt32))) ∧
      endSt.jvmHeap.readField? (.heapRef outAddr) "macroCell" =
        some (.ext (.macroCell (Algorithm.hashLifeStep m))) := by
  obtain ⟨objs, rfl⟩ : ∃ objs, jh = ⟨objs, []⟩ := ⟨jh.objects, by cases jh; simp_all⟩
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 2 := ⟨recDepth - 2, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 80 := ⟨fuel - 80, by omega⟩
  have hlev : m.level = d.toUInt32 := Algorithm.level_eq_of_WFd hwf (by omega)
  have hcssEq : Algorithm.centeredSubSubnodeSizeFast m = m.size := by
    rw [Algorithm.centeredSubSubnodeSizeFast_eq_centeredSubSubnodeSize_Impl hwf h5]
    unfold Algorithm.needToExpand at hnoExp
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hnoExp
    exact hnoExp.2
  have hcmpGt : (if m.level == 4 then (0 : UInt32) else if m.level < 4 then 4294967295 else 1) = 1 := by
    rw [hlev]
    have hne : (d.toUInt32 == 4) = false := beq_false_of_ne (fun h => by
      have := congrArg UInt32.toNat h
      rw [UInt32.toNat_ofNat_of_lt' (by change d < 4294967296; omega)] at this
      change d = 4 at this; omega)
    have hlt : ¬ (d.toUInt32 < 4) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by change d < 4294967296; omega)]
      change ¬ (d < 4); omega
    simp [hne, hlt]
  have hcellM : ∃ hh' a b c d', m = .cellNode hh' a b c d' := by
    cases m with | level4Node _ _ _ _ _ => cases hwf; omega | cellNode hh' a b c d' => exact ⟨hh', a, b, c, d', rfl⟩
  obtain ⟨hh', a, b, c, d', hmEq⟩ := hcellM
  subst hmEq
  let jhAlloc : Jvm.JvmHeap HlStepExt :=
    ⟨objs.push (.instance "com/alexvanyo/composelife/model/HashLifeCellState" []), []⟩
  have hoffAlloc : jhAlloc.readField? (.heapRef csAddr) "offset" = some (.i64 (hlsPackCoord32 ox oy)) :=
    (hls_heapExtends_push objs _).readField_eq hoff
  obtain ⟨sStep, hstepEq, hStepS, hStepE⟩ :=
    hlStep_computeNextGeneration_cell_sound d h5 h30 r (by omega) (.cellNode hh' a b c d') hwf hok true hp hsound jhAlloc rfl
  simp only [↓reduceIte] at hstepEq
  have hstepDef : ∃ sd,
      Jvm.runJvmRes (hlStepHooks (r + 1)) 25 HashLifeAlgorithm_computeNextGeneration_default_prog
        (hlStepInitState [(0, .ext .algo), (1, .ext (.macroCell (.cellNode hh' a b c d'))),
          (2, .i32 0), (3, .i32 1), (4, .null)] hp jhAlloc) =
        some (.ext (.macroCell (Algorithm.hashLifeStep (.cellNode hh' a b c d'))), sd) ∧
      sd.heap = sStep.heap ∧ sd.jvmHeap = sStep.jvmHeap := by
    change ∃ sd, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks r)) 25 _ _ = _ ∧ _ ∧ _
    generalize hlStepHooks r = sub0 at hstepEq ⊢
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · hls_norm; jvm_to_fast; hls_step
      rw [hls_runFast_invokespecial (hls_call_computeNextGen_cell hstepEq)]
      hls_step
    · rfl
    · rfl
  obtain ⟨sd, hsdEq, hsdHp, hsdJh⟩ := hstepDef
  have hdelta : hlsIntOffsetPlus (hlsPackCoord32 ox oy)
      (({ toBitVec := BitVec.signExtend 64 ((1 : UInt32) <<< (d.toUInt32 - 2 &&& 31)).toBitVec } : UInt64) <<<
        ((32 : UInt32) &&& 63).toUInt64 ||| ((1 : UInt32) <<< (d.toUInt32 - 2 &&& 31)).toUInt64) =
      hlsPackCoord32 (ox + Algorithm.stepOffsetDeltaUInt d.toUInt32) (oy + Algorithm.stepOffsetDeltaUInt d.toUInt32) := by
    rw [hls_pack_signExt_eq_packCoord32, hls_shl_and31, hls_stepOffsetDeltaUInt_eq d h5 h30,
      hls_intOffsetPlus_packCoord32]
  have hinitObj : sd.jvmHeap.get? objs.size = some (.instance "com/alexvanyo/composelife/model/HashLifeCellState" []) := by
    rw [hsdJh]; exact hStepE.1 objs.size _ (hls_get_push objs _)
  have hlenBound : objs.size < sd.jvmHeap.objects.size := by
    have h1 := hinitObj
    unfold Jvm.JvmHeap.get? at h1
    have h2 : sd.jvmHeap.objects.toList[objs.size]? =
        some (.instance "com/alexvanyo/composelife/model/HashLifeCellState" []) := by simpa using h1
    exact (List.getElem?_eq_some_iff.mp h2).1
  refine ⟨objs.size, ?_⟩
  change ∃ endSt, Jvm.runJvmResFast (hlStepHooksOf (hlStepHooks (r + 1))) _ _ _ _ _ =
      some (.heapRef objs.size, endSt) ∧ _ ∧ _ ∧ _ ∧ _
  generalize hlStepHooks (r + 1) = sub at hsdEq ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change Jvm.runJvmResFast _ _ _ _ _ _ = some (.heapRef objs.size, _)
    hls_step
    rw [hloc1, hls_runFast_invokevirtual (hls_call_hlcs_getMacroCell hmc)]
    hls_step
    rw [hcmpGt]; hls_step
    rw [hcssEq]; simp only [beq_self_eq_true, ↓reduceIte]; hls_step
    rw [hloc1, hls_runFast_invokevirtual (hls_call_hlcs_getOffset hoffAlloc)]
    hls_step
    rw [hlev]; hls_step
    rw [hloc2, hdelta, hls_runFast_invokestatic (hls_call_computeNextGen_cell_default hsdEq)]
    hls_step
  · simp only [hsdHp]; exact hStepS
  · -- Heap extends ⟨objs, []⟩: `sd.jvmHeap.setFast objs.size ...` only modifies index `objs.size ≥ objs.size`!
    have hE0 : HlHeapExtends ⟨objs, []⟩ sd.jvmHeap := by
      rw [hsdJh]; exact (hls_heapExtends_push objs _).trans hStepE
    refine ⟨fun addr o ha => ?_, hE0.2⟩
    rcases hsd : sd.jvmHeap with ⟨sObjs, sStat⟩
    rw [hsd] at hE0
    have hgetSd := hE0.1 addr o ha
    have hlt : addr < objs.size := by
      unfold Jvm.JvmHeap.get? at ha
      exact (List.getElem?_eq_some_iff.mp (by simpa using ha)).1
    have hne : objs.size ≠ addr := by omega
    unfold Jvm.JvmHeap.get? at hgetSd ⊢
    unfold Jvm.JvmHeap.setFast
    dsimp only at hgetSd ⊢
    have hmem : sObjs.toList[addr]? = some o := by simpa using hgetSd
    simpa [Array.toList_setIfInBounds, List.getElem?_set_ne hne] using hmem
  · rcases hsd : sd.jvmHeap with ⟨sObjs, sStat⟩
    rw [hsd] at hlenBound
    unfold Jvm.JvmHeap.readField? Jvm.JvmHeap.setFast
    dsimp only
    have hltL : objs.size < sObjs.toList.length := hlenBound
    simp [List.getElem?_set_self hltL]
  · rcases hsd : sd.jvmHeap with ⟨sObjs, sStat⟩
    rw [hsd] at hlenBound
    unfold Jvm.JvmHeap.readField? Jvm.JvmHeap.setFast
    dsimp only
    have hltL : objs.size < sObjs.toList.length := hlenBound
    simp [List.getElem?_set_self hltL]

theorem hlStep_computeNextGenerationImpl_sound (recDepth : Nat) {d : Nat}
    (h4 : 4 ≤ d) (h28 : d ≤ 28) (hrec : 10 * (d + 2) + 14 ≤ recDepth)
    (ox oy : Int32) (m : Algorithm.MacroCell) (hwf : Algorithm.WFd m d) (hok : Algorithm.HashOK m)
    (hp : HlStepHeap) (hsound : hp.caches.Sound)
    (jh : Jvm.JvmHeap HlStepExt) (hstat : jh.statics = [])
    (csAddr : Nat)
    (hoff : jh.readField? (.heapRef csAddr) "offset" = some (.i64 (hlsPackCoord32 ox oy)))
    (hmc : jh.readField? (.heapRef csAddr) "macroCell" = some (.ext (.macroCell m))) :
    let prep := Algorithm.prepareStep m
    ∃ outAddr endSt,
      Jvm.runJvmRes (hlStepHooks recDepth) 200 HashLifeAlgorithm_computeNextGenerationImpl_prog
        (hlStepInitState [(0, .ext .algo), (1, .heapRef csAddr)] hp jh) =
        some (.heapRef outAddr, endSt) ∧
      endSt.heap.caches.Sound ∧
      HlHeapExtends jh endSt.jvmHeap ∧
      endSt.jvmHeap.readField? (.heapRef outAddr) "offset" =
        some (.i64 (hlsPackCoord32 (ox + prep.offsetDelta) (oy + prep.offsetDelta))) ∧
      endSt.jvmHeap.readField? (.heapRef outAddr) "macroCell" =
        some (.ext (.macroCell (Algorithm.hashLifeStep prep.macroCell))) := by
  dsimp only [Algorithm.prepareStep]
  have hlev : m.level = d.toUInt32 := Algorithm.level_eq_of_WFd hwf (by omega)
  cases hneed : Algorithm.needToExpand m with
  | false =>
    have h5 : 5 ≤ d := by
      unfold Algorithm.needToExpand at hneed
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UInt32.le_iff_toNat_le] at hneed
      rw [hlev, UInt32.toNat_ofNat_of_lt' (by change d < 4294967296; omega)] at hneed
      change ¬ (d ≤ 4) ∧ _ at hneed; omega
    obtain ⟨outAddr, endSt, hrun, hS, hE, hO, hM⟩ :=
      hlStep_computeNextGenerationImpl_at2_ready_sound recDepth h5 (by omega) (by omega)
        ox oy m hwf hok hneed hp hsound jh hstat csAddr hoff hmc 198 (by omega)
        (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.ext .algo)) 1 (.heapRef csAddr)) 2 (.ext .algo))
        rfl rfl
    refine ⟨outAddr, endSt, ?_, hS, hE, ?_, hM⟩
    · hls_norm; jvm_to_fast; jvm_step_n 2; hls_norm
      exact hrun
    · rw [hlev]; exact hO
  | true =>
    obtain ⟨objs, rfl⟩ : ∃ objs, jh = ⟨objs, []⟩ := ⟨jh.objects, by cases jh; simp_all⟩
    obtain ⟨hwE, _⟩ := Algorithm.expandCentered_spec hwf (by omega)
    have hokE : Algorithm.HashOK (Algorithm.expandCentered m) := Algorithm.HashOK_expandCentered hok
    have hnoExpE : Algorithm.needToExpand (Algorithm.expandCentered m) = false :=
      hls_expandCentered_needToExpand_false hwf h28
    have hlevE : (Algorithm.expandCentered m).level = (d + 2).toUInt32 :=
      Algorithm.level_eq_of_WFd hwE (by omega)
    let deltaE := Algorithm.expandOffsetDeltaUInt m.level
    let jhExp : Jvm.JvmHeap HlStepExt :=
      ⟨objs.push (.instance "com/alexvanyo/composelife/model/HashLifeCellState"
        [("offset", .i64 (hlsPackCoord32 (ox + deltaE) (oy + deltaE))),
         ("macroCell", .ext (.macroCell (Algorithm.expandCentered m)))]), []⟩
    have hoffExp : jhExp.readField? (.heapRef objs.size) "offset" =
        some (.i64 (hlsPackCoord32 (ox + deltaE) (oy + deltaE))) :=
      hls_readField_push objs _ _ "offset" _ rfl
    have hmcExp : jhExp.readField? (.heapRef objs.size) "macroCell" =
        some (.ext (.macroCell (Algorithm.expandCentered m))) :=
      hls_readField_push objs _ _ "macroCell" _ rfl
    have hplusDelta : hlsIntOffsetPlus (hlsPackCoord32 ox oy) (hlsPackCoord32 deltaE deltaE) =
        hlsPackCoord32 (ox + deltaE) (oy + deltaE) := hls_intOffsetPlus_packCoord32 ox oy deltaE deltaE
    have haddAssoc : ∀ a : Int32, a + deltaE + Algorithm.stepOffsetDeltaUInt (d + 2).toUInt32 =
        a + (deltaE + Algorithm.stepOffsetDeltaUInt (Algorithm.expandCentered m).level) := by
      intro a; rw [hlevE, Int32.add_assoc]
    obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 1 := ⟨recDepth - 1, by omega⟩
    by_cases hd4 : d = 4
    · -- Level 4: compareUnsigned(4, 4) = 0 ≤ 0 → jumps straight to expandCentered
      subst hd4
      have hready := fun (fuel : Nat) (hf : 80 ≤ fuel) (locs : Nat → HlStepVal)
          (hl1 : locs 1 = .heapRef objs.size) (hl2 : locs 2 = .ext .algo) =>
        hlStep_computeNextGenerationImpl_at2_ready_sound (r + 1) (by omega) (by omega) (by omega)
          (ox + deltaE) (oy + deltaE) (Algorithm.expandCentered m) hwE hokE hnoExpE hp hsound jhExp rfl
          objs.size hoffExp hmcExp fuel hf locs hl1 hl2
      have hstep : ∃ outAddr endSt,
          Jvm.runJvmRes (hlStepHooks (r + 1)) 200 HashLifeAlgorithm_computeNextGenerationImpl_prog
            (hlStepInitState [(0, .ext .algo), (1, .heapRef csAddr)] hp ⟨objs, []⟩) =
            some (.heapRef outAddr, endSt) ∧
          endSt.heap.caches.Sound ∧
          HlHeapExtends jhExp endSt.jvmHeap ∧
          endSt.jvmHeap.readField? (.heapRef outAddr) "offset" =
            some (.i64 (hlsPackCoord32 (ox + deltaE + Algorithm.stepOffsetDeltaUInt (4 + 2).toUInt32)
                                       (oy + deltaE + Algorithm.stepOffsetDeltaUInt (4 + 2).toUInt32))) ∧
          endSt.jvmHeap.readField? (.heapRef outAddr) "macroCell" =
            some (.ext (.macroCell (Algorithm.hashLifeStep (Algorithm.expandCentered m)))) := by
        obtain ⟨outAddr, endSt, hrun2, hS2, hE2, hO2, hM2⟩ := hready 175 (by omega)
          (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.ext .algo))
              1 (.heapRef csAddr)) 2 (.ext .algo)) 3 (.ext (.macroCell m))) 4 (.i32 1))
            5 (.ext .algo)) 6 (.heapRef objs.size)) 2 (.ext .algo)) 1 (.heapRef objs.size))
          (by simp [Jvm.setLocal]) (by simp [Jvm.setLocal])
        refine ⟨outAddr, endSt, ?_, hS2, hE2, hO2, hM2⟩
        change Jvm.runJvmRes (hlStepHooksOf (hlStepHooks r)) 200 _ _ = _
        apply Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl
        have hstepPre :
            Jvm.runJvmResFast (hlStepHooksOf (hlStepHooks r)) 200 HashLifeAlgorithm_computeNextGenerationImpl_prog
              0 HashLifeAlgorithm_computeNextGenerationImpl_prog
              (hlStepInitState [(0, .ext .algo), (1, .heapRef csAddr)] hp ⟨objs, []⟩) =
            Jvm.runJvmResFast (hlStepHooksOf (hlStepHooks r)) 175 HashLifeAlgorithm_computeNextGenerationImpl_prog
              2 (HashLifeAlgorithm_computeNextGenerationImpl_prog.drop 2)
              ⟨2, [],
                Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                  (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.ext .algo))
                    1 (.heapRef csAddr)) 2 (.ext .algo)) 3 (.ext (.macroCell m))) 4 (.i32 1))
                  5 (.ext .algo)) 6 (.heapRef objs.size)) 2 (.ext .algo)) 1 (.heapRef objs.size),
                jhExp, hp⟩ := by
          generalize hlStepHooks r = sub
          hls_norm; hls_step
          rw [hls_runFast_invokevirtual (hls_call_hlcs_getMacroCell hmc)]
          hls_step
          rw [hlev]; hls_step
          rw [hls_runFast_invokestatic (hls_call_expandCentered hoff hmc), hplusDelta, hls_allocFast_eq]
          dsimp only [jhExp]
          generalize Algorithm.expandCentered m = mE
          generalize hlsPackCoord32 (ox + deltaE) (oy + deltaE) = offE
          hls_step
          rw [hls_runFast_goto]
        exact hstepPre.trans hrun2
      obtain ⟨outAddr, endSt, h1, hS2, hE2, hO2, hM2⟩ := hstep
      refine ⟨outAddr, endSt, h1, hS2, (hls_heapExtends_push objs _).trans hE2, ?_, hM2⟩
      rw [haddAssoc ox, haddAssoc oy] at hO2; exact hO2
    · -- Level ≥ 5 with centeredSubSubnodeSize ≠ size → lcmp ≠ 0 → jumps to expandCentered
      have h5 : 5 ≤ d := by omega
      have hcmpGt : (if m.level == 4 then (0 : UInt32) else if m.level < 4 then 4294967295 else 1) = 1 := by
        rw [hlev]
        have hne : (d.toUInt32 == 4) = false := beq_false_of_ne (fun h => by
          have := congrArg UInt32.toNat h
          rw [UInt32.toNat_ofNat_of_lt' (by change d < 4294967296; omega)] at this
          change d = 4 at this; omega)
        have hlt : ¬ (d.toUInt32 < 4) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by change d < 4294967296; omega)]
          change ¬ (d < 4); omega
        simp [hne, hlt]
      have hcssNe : Algorithm.centeredSubSubnodeSizeFast m ≠ m.size := by
        rw [Algorithm.centeredSubSubnodeSizeFast_eq_centeredSubSubnodeSize_Impl hwf h5]
        unfold Algorithm.needToExpand at hneed
        have hnotLe4 : ¬ (m.level ≤ 4) := by
          rw [hlev, UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by change d < 4294967296; omega)]
          change ¬ (d ≤ 4); omega
        simp only [hnotLe4, decide_false, Bool.false_or, bne_iff_ne] at hneed
        exact hneed
      have hcellM : ∃ hh' a b c d', m = Algorithm.MacroCell.cellNode hh' a b c d' := by
        cases m with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at hwf; omega | cellNode hh' a b c d' => exact ⟨hh', a, b, c, d', rfl⟩
      obtain ⟨hh', a, b, c, d', hmEq⟩ := hcellM
      subst hmEq
      have hbeq : (Algorithm.centeredSubSubnodeSizeFast (Algorithm.MacroCell.cellNode hh' a b c d') ==
          (Algorithm.MacroCell.cellNode hh' a b c d').size) = false := beq_false_of_ne hcssNe
      obtain ⟨outAddr, endSt, hrun2, hS2, hE2, hO2, hM2⟩ :=
        hlStep_computeNextGenerationImpl_at2_ready_sound (r + 1) (by omega) (by omega) (by omega)
          (ox + deltaE) (oy + deltaE) (Algorithm.expandCentered (Algorithm.MacroCell.cellNode hh' a b c d')) hwE hokE hnoExpE hp hsound jhExp rfl
          objs.size hoffExp hmcExp 164 (by omega)
          (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.ext .algo))
              1 (.heapRef csAddr)) 2 (.ext .algo)) 3 (.ext (.macroCell (Algorithm.MacroCell.cellNode hh' a b c d')))) 4 (.i32 1))
            5 (.ext .algo)) 6 (.heapRef objs.size)) 2 (.ext .algo)) 1 (.heapRef objs.size))
          (by simp [Jvm.setLocal]) (by simp [Jvm.setLocal])
      refine ⟨outAddr, endSt, ?_, hS2, (hls_heapExtends_push objs _).trans hE2, ?_, hM2⟩
      · change Jvm.runJvmRes (hlStepHooksOf (hlStepHooks r)) 200 _ _ = _
        apply Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl
        have hstepPre :
            Jvm.runJvmResFast (hlStepHooksOf (hlStepHooks r)) 200 HashLifeAlgorithm_computeNextGenerationImpl_prog
              0 HashLifeAlgorithm_computeNextGenerationImpl_prog
              (hlStepInitState [(0, .ext .algo), (1, .heapRef csAddr)] hp ⟨objs, []⟩) =
            Jvm.runJvmResFast (hlStepHooksOf (hlStepHooks r)) 164 HashLifeAlgorithm_computeNextGenerationImpl_prog
              2 (HashLifeAlgorithm_computeNextGenerationImpl_prog.drop 2)
              ⟨2, [],
                Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                  (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.ext .algo))
                    1 (.heapRef csAddr)) 2 (.ext .algo)) 3 (.ext (.macroCell (Algorithm.MacroCell.cellNode hh' a b c d')))) 4 (.i32 1))
                  5 (.ext .algo)) 6 (.heapRef objs.size)) 2 (.ext .algo)) 1 (.heapRef objs.size),
                jhExp, hp⟩ := by
          generalize hlStepHooks r = sub
          hls_norm; hls_step
          rw [hls_runFast_invokevirtual (hls_call_hlcs_getMacroCell hmc)]
          hls_step
          rw [hcmpGt]; hls_step
          rw [hbeq]
          cases (Algorithm.centeredSubSubnodeSizeFast (Algorithm.MacroCell.cellNode hh' a b c d')).toBitVec.slt
              (Algorithm.MacroCell.cellNode hh' a b c d').size.toBitVec <;> (
            hls_step
            rw [hls_runFast_invokestatic (hls_call_expandCentered hoff hmc), hplusDelta, hls_allocFast_eq]
            dsimp only [jhExp]
            generalize Algorithm.expandCentered (Algorithm.MacroCell.cellNode hh' a b c d') = mE
            generalize hlsPackCoord32 (ox + deltaE) (oy + deltaE) = offE
            hls_step
            rw [hls_runFast_goto])
        exact hstepPre.trans hrun2
      · rw [haddAssoc ox, haddAssoc oy] at hO2; exact hO2

/-- **C1 Master Bytecode Theorem (`HashLifeAlgorithm.computeNextGeneration`)**:
Executing the real lifted JVM bytecode of `HashLifeAlgorithm_computeNextGeneration_2_prog`
(including tracing, `access$computeNextGenerationImpl`, `computeNextGenerationImpl`,
`expandCentered`, `CellNode.computeNextGeneration`, `Level4Node.computeNextGeneration`,
`computeNextGeneration$1$1`, `computeNextGenerationMemoized`, `makeCanonical`, and all 5
explicit caches + cache-miss lambdas) preserves `HlStepCaches.Sound` and `HlHeapExtends` and
returns a `HashLifeCellState` whose `(offset, macroCell)` matches `Algorithm.prepareStep` +
`Algorithm.hashLifeStep` (and hence `Algorithm.hashLifeNextGeneration`). -/
theorem hlStep_computeNextGeneration_2_sound (recDepth : Nat) {d : Nat}
    (h4 : 4 ≤ d) (h28 : d ≤ 28) (hrec : 10 * (d + 2) + 16 ≤ recDepth)
    (ox oy : Int32) (m : Algorithm.MacroCell) (hwf : Algorithm.WFd m d) (hok : Algorithm.HashOK m)
    (hp : HlStepHeap) (hsound : hp.caches.Sound)
    (jh : Jvm.JvmHeap HlStepExt) (hstat : jh.statics = [])
    (csAddr : Nat)
    (hoff : jh.readField? (.heapRef csAddr) "offset" = some (.i64 (hlsPackCoord32 ox oy)))
    (hmc : jh.readField? (.heapRef csAddr) "macroCell" = some (.ext (.macroCell m))) :
    let prep := Algorithm.prepareStep m
    ∃ outAddr endSt,
      Jvm.runJvmResWithHandlers (hlStepHooks recDepth) HashLifeAlgorithm_computeNextGeneration_2_handlers
        (fun _ _ => none) 100 HashLifeAlgorithm_computeNextGeneration_2_prog
        (hlStepInitState [(0, .ext .algo), (1, .heapRef csAddr)] hp jh) =
        some (.returned (.heapRef outAddr), endSt) ∧
      endSt.heap.caches.Sound ∧
      HlHeapExtends jh endSt.jvmHeap ∧
      endSt.jvmHeap.readField? (.heapRef outAddr) "offset" =
        some (.i64 (hlsPackCoord32 (ox + prep.offsetDelta) (oy + prep.offsetDelta))) ∧
      endSt.jvmHeap.readField? (.heapRef outAddr) "macroCell" =
        some (.ext (.macroCell (Algorithm.hashLifeStep prep.macroCell))) := by
  obtain ⟨objs, rfl⟩ : ∃ objs, jh = ⟨objs, []⟩ := ⟨jh.objects, by cases jh; simp_all⟩
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 2 := ⟨recDepth - 2, by omega⟩
  obtain ⟨outAddr, sImpl, hImpl, hSImpl, hEImpl, hOImpl, hMImpl⟩ :=
    hlStep_computeNextGenerationImpl_sound r h4 h28 (by omega) ox oy m hwf hok hp hsound ⟨objs, []⟩ rfl csAddr hoff hmc
  have hacc : ∃ sa,
      Jvm.runJvmRes (hlStepHooks (r + 1)) 15 HashLifeAlgorithm_access_computeNextGenerationImpl_prog
        (hlStepInitState [(0, .ext .algo), (1, .heapRef csAddr)] hp ⟨objs, []⟩) =
        some (.heapRef outAddr, sa) ∧
      sa.heap = sImpl.heap ∧ sa.jvmHeap = sImpl.jvmHeap := by
    change ∃ sa, Jvm.runJvmRes (hlStepHooksOf (hlStepHooks r)) 15 _ _ = _ ∧ _ ∧ _
    generalize hlStepHooks r = sub at hImpl ⊢
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · hls_norm; jvm_to_fast; hls_step
      rw [hls_runFast_invokespecial (hls_call_computeNextGenImpl hImpl)]
      hls_step
    · rfl
    · rfl
  obtain ⟨sa, hsaEq, hsaHp, hsaJh⟩ := hacc
  refine ⟨outAddr, ?_⟩
  change ∃ endSt, Jvm.runJvmResWithHandlers (hlStepHooksOf (hlStepHooks (r + 1))) _ _ 100 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
  generalize hlStepHooks (r + 1) = sub1 at hsaEq ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · hls_norm; jvm_to_fast; hls_step
    rw [hls_runFastH_invokestatic (hls_call_access_computeNextGenImpl hsaEq)]
    hls_step
  · simp only [hsaHp]; exact hSImpl
  · rw [hsaJh]; exact hEImpl
  · rw [hsaJh]; exact hOImpl
  · rw [hsaJh]; exact hMImpl

end Algorithm.KotlinJvmVerification

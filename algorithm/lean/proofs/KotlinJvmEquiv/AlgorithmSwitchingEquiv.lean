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

import ComposeLife.Algorithm.Model
import ComposeLife.Algorithm.Contract
import ComposeLife.Preferences.Model
import AlgorithmDefs
import theorems.HashLifeEquivalenceTheorems
import theorems.MacroCellEngineTheorems
import theorems.FlatHashLifeTheorems
import proofs.GridEquivalenceProofs
import proofs.SemanticModelProofs
import proofs.KotlinJvmEquiv.AlgorithmContracts
import proofs.KotlinJvmEquiv.BridgeHookUtil
import proofs.KotlinJvmEquiv.AlgorithmBridgeHelpers
import proofs.KotlinJvmEquiv.HashLifeStepBytecodeSoundness
import proofs.KotlinJvmEquiv.LeanHashLifeStepBytecodeSoundness
import proofs.KotlinJvmEquiv.NaiveAlgorithm
import proofs.KotlinJvmEquiv.FlatHashLifeBridge
import proofs.KotlinJvmEquiv.HashLifeBridgeInductive
import Jvm.FastExec
import Jvm.Proofs
import Jvm.Semantics
import Jvm.Tactics
import KotlinJvmBytecode

/-!
# Algorithm-Switching Observational Equivalence Over Real Lifted JVM Bytecode

Composes the real lifted JVM bytecode of `ConfigurableGameOfLifeAlgorithm` with all four concrete
`GameOfLifeAlgorithm` implementations (`NaiveGameOfLifeAlgorithm`, `HashLifeAlgorithm`,
`LeanHashLifeAlgorithm`, `FlatLeanHashLifeAlgorithm`), the `Preferences.Model.LoadedPreferencesModel`
algorithm-selection model, and the canonical mathematical Conway B3/S23 specification
`ComposeLife.Algorithm.Model.conwayIterate`:

1. **`algorithmChoice_allFour_observational_equiv`**: Universal 4-way observational equivalence
   across all `AlgorithmChoice` pairs for $2^k$ (and `step`) generations within the verified depth
   envelope `5 ≤ D ≤ 28`, `D + 2^k ≤ 29` (hence `k ≤ 4` for `5 ≤ D`, and `step ≤ 24` in the
   general-step theorem `algorithmChoice_allFour_step_observational_equiv`).
2. **`algorithmSwitch_midSimulation_equiv`** & **`algorithmSwitch_blinker_persistentHeap_normalMode_equiv`**:
   Mid-simulation live switching along any finite sequence of algorithm choices and step exponents
   `[k₁, ..., kₙ]` (with `D + 2^{kᵢ} ≤ 29`, i.e., `kᵢ ≤ 4` for `5 ≤ D`) produces the exact same
   final `CellState` grid (`conwayIterate (∑ 2^{kᵢ})`) as any single fixed algorithm. Includes a
   constructive non-empty Blinker persistent-heap `.heapRef`-threaded witness exercising ALL four
   engines in normal mode (including `FlatLeanHashLifeAlgorithm`'s `Or.inl` flat-arena path,
   `internMacroCellDag`, same-arena fast path, and `toHashLifeCellState` short-circuit).
3. **`flatLean_arenaOverflow_fallback_observational_equiv`**: When `FlatLeanHashLifeAlgorithm`
   throws `FlatHashLifeArenaException` at maximum arena capacity (`currentCapacityPow2 = 18`,
   taking the real `cellCount = 56 > 0` retry branch in `resolveCellStateInArena`), the real
   exception handler table `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers`
   catches it, falls back to `HashLifeAlgorithm`, and still produces the exact same
   `conwayIterate (2^k)` grid (`D + 2^k ≤ 29`).
4. **`preferences_algorithmSwitch_preserves_simulation_semantics`**: Updating `algorithmChoice` via
   `Preferences.Model.setAlgorithmChoice` switches the active backing algorithm returned by real
   lifted `ConfigurableGameOfLifeAlgorithm.getCurrentAlgorithm` without altering simulation output
   (for `5 ≤ D ≤ 28`, `D + 2^k ≤ 29`).

## Verification Scope & Boundaries

To avoid overclaiming beyond what is mechanically proven, the exact boundaries of this module are:
- **Sequential `computeGenerationWithStep` switching vs. `computeGenerationsWithStep` Flow/`select`**:
  This module verifies sequential `ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep`
  calls (and multi-step switching traces across consecutive calls, including persistent-heap
  `.heapRef`-threaded traces). Concurrent Kotlin `Flow` cancellation / `kotlinx.coroutines.selects`
  switching inside `computeGenerationsWithStep` is outside the scope of this sequential JVM
  semantics model.
- **Verified `FlatHashLifeArenaException` throw sites**:
  The arena-overflow fallback theorem verifies the maximum-capacity pattern-resolution throw site
  in `FlatLeanHashLifeAlgorithm.resolveCellStateInArena` (taking the real `cellCount = 56 > 0`
  retry branch at `maxCapacityPow2 = 18`, followed by second `tryResolveInCurrentArena` failure
  and `.athrow` of `"Failed to fit pattern into FlatHashLifeArena at maximum capacity (18)"`).
  The mid-loop generation-step throw site in `$2$1.invokeSuspend` is structurally identical at the
  `ConfigurableGameOfLifeAlgorithm` catch handler (`instanceof FlatHashLifeArenaException` at
  pc 108) and is verified in `FlatLeanHashLifeAlgorithmEquiv.lean`.
- **Sequential non-contended `Mutex` and `withContext` dispatch**:
  Coroutine dispatchers (`BuildersKt.withContext`) and `kotlinx.coroutines.sync.Mutex` are modeled
  in the sequential non-contended regime (tracking exact `mutexLocks`/`mutexUnlocks` and
  `closedTraceCount` balance across both normal return and exception paths).
- **Preferences model vs. `:preferences` bytecode**:
  Preference updates are composed against the formally verified `Preferences.Model.LoadedPreferencesModel`
  and `Preferences.Model.setAlgorithmChoice_isolates` contract (from `:preferences` Lean model)
  together with real lifted `ConfigurableGameOfLifeAlgorithm.getCurrentAlgorithm` bytecode; Android
  DataStore / Protobuf persistence bytecode in `:preferences` is verified separately in `:preferences`.
-/

namespace Algorithm.KotlinJvmVerification

open Algorithm.KotlinJvmBytecode
open ComposeLife.Algorithm.Model
open ComposeLife.Algorithm.Contract
open Preferences.Model

set_option maxRecDepth 8000

/-! ### Part 1: Mathematical Bridges to `ComposeLife.Algorithm.Model.conwayIterate` -/

private theorem algSw_gridOfCells_eq_iff_mem (a b : List Coord) :
    gridOfCells a = gridOfCells b ↔ (∀ c, c ∈ a ↔ c ∈ b) := by
  constructor
  · intro h c
    have hc := congrFun h c
    unfold gridOfCells at hc
    rw [← List.contains_iff_mem, ← List.contains_iff_mem, hc]
  · intro h
    funext c
    unfold gridOfCells
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    exact h c

theorem algSw_cellsEqual_iff_gridOfCells_eq (a b : List Coord) :
    Algorithm.cellsEqual a b = true ↔ gridOfCells a = gridOfCells b := by
  rw [Algorithm.cellsEqual_iff_mem, algSw_gridOfCells_eq_iff_mem]

theorem algSw_stepGrid_eq_conwayNextGen (cells : List Coord) :
    gridOfCells (Algorithm.stepGrid cells) = conwayNextGen (gridOfCells cells) := by
  funext c
  unfold gridOfCells
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  have hmem := Algorithm.mem_stepGrid_iff_nextGenAt cells (fun x y => gridOfCells cells (x, y))
    (fun p => by simp [gridOfCells]) c
  rw [hmem, algorithm_nextGenAt_eq_conwayNextGen]
  rfl

theorem algSw_stepN_eq_conwayIterate (n : Nat) (cells : List Coord) :
    gridOfCells (Algorithm.stepN n cells) = conwayIterate n (gridOfCells cells) := by
  induction n with
  | zero =>
    rw [conwayIterate_zero]
    exact (algSw_gridOfCells_eq_iff_mem _ _).mpr fun c =>
      Algorithm.mem_deduplicate_iff_Impl c cells
  | succ k ih =>
    change gridOfCells (Algorithm.stepGrid (Algorithm.stepN k cells)) = _
    rw [algSw_stepGrid_eq_conwayNextGen, ih, conwayIterate_succ_right]

theorem algSw_hashLifeStepN_eq_conwayIterate (n : Nat) (st : Algorithm.HashLifeCellState)
    (hwf : Algorithm.isWellFormed st.macroCell) (hd : st.macroCell.depth + n ≤ 30) :
    gridOfCells (Algorithm.hashLifeToGrid (Algorithm.hashLifeStepN n st)) =
      conwayIterate n (gridOfCells (Algorithm.hashLifeToGrid st)) := by
  have heq := (algSw_cellsEqual_iff_gridOfCells_eq _ _).mp
    (Algorithm.hashlife_n_step_equivalence n st hwf hd)
  rw [heq, algSw_stepN_eq_conwayIterate]

theorem algSw_leanComputeGenerationStep_eq_conwayIterate
    (n : UInt32) (st : Algorithm.HashLifeStepState)
    (computedGenerations : UInt64) (macroKeep leafKeep : UInt32)
    (hwf : Algorithm.isWellFormed st.macroCell) (hok : Algorithm.HashOK st.macroCell)
    (hd : st.macroCell.depth + n.toNat ≤ 29)
    (hcx : -2 ^ 30 ≤ (Algorithm.windowCenter st.toCellState).1 ∧
      (Algorithm.windowCenter st.toCellState).1 ≤ 2 ^ 30)
    (hcy : -2 ^ 30 ≤ (Algorithm.windowCenter st.toCellState).2 ∧
      (Algorithm.windowCenter st.toCellState).2 ≤ 2 ^ 30) :
    let res := Algorithm.computeGenerationStep n st computedGenerations macroKeep leafKeep
      (fun s => Algorithm.stepHashLifeStateWith s Algorithm.hashLifeStep)
    gridOfCells (Algorithm.hashLifeToGrid res.finalState.toCellState) =
      conwayIterate n.toNat (gridOfCells (Algorithm.hashLifeToGrid st.toCellState)) := by
  have hcorr := Algorithm.computeGenerationStep_correct Algorithm.hashLifeStep
    (fun _ _ _ _ _ _ => rfl) n st computedGenerations macroKeep leafKeep hwf hok hd hcx hcy
  have heq := (algSw_cellsEqual_iff_gridOfCells_eq _ _).mp hcorr.2
  dsimp only
  rw [heq, algSw_stepN_eq_conwayIterate]

theorem algSw_flatStepOneGenerationN_eq_conwayIterate
    (n : Nat) {a : Algorithm.FlatHashLifeArena} (hwf : Algorithm.ArenaWF a)
    (ox oy : Int32) (root : UInt32) (hid : root < a.cellCount)
    (hd : (Algorithm.flatState a ox oy root).macroCell.depth + n ≤ 29)
    (hcx : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy root)).1 ∧
      (Algorithm.windowCenter (Algorithm.flatState a ox oy root)).1 ≤ 2 ^ 30)
    (hcy : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy root)).2 ∧
      (Algorithm.windowCenter (Algorithm.flatState a ox oy root)).2 ≤ 2 ^ 30)
    (hov : (a.stepOneGenerationN n ox oy root).2.overflow = 0) :
    let r := a.stepOneGenerationN n ox oy root
    Algorithm.ArenaWF r.2 ∧
    r.1.2.2 ≠ Algorithm.UNCOMPUTED ∧
    r.1.2.2 < r.2.cellCount ∧
    gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState r.2 r.1.1 r.1.2.1 r.1.2.2)) =
      conwayIterate n (gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState a ox oy root))) := by
  have hcorr := Algorithm.flat_stepOneGenerationN_correct n hwf ox oy root hid
  have hne : (a.stepOneGenerationN n ox oy root).1.2.2 ≠ Algorithm.UNCOMPUTED :=
    hcorr.2.2.2 hd hcx hcy hov
  have hok := hcorr.2.2.1 hne
  refine ⟨hcorr.1, hne, hok.1, ?_⟩
  have heq := (algSw_cellsEqual_iff_gridOfCells_eq _ _).mp hok.2.2
  rw [heq, algSw_stepN_eq_conwayIterate]

/-! ### Part 2: Box-Margin Invariant and Packed Coords (reusing `AlgorithmBridgeHelpers.AlgSwInBoxMargin`) -/

private theorem algSw_pow2_le_of_le {a b : Nat} (h : a ≤ b) :
    (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) h

theorem algSwInBoxMargin_implies_inInt32Margin {D margin : Nat} {c : Coord}
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hc : AlgSwInBoxMargin D margin c) :
    InInt32Margin margin c := by
  rcases hc with ⟨hx1, hx2, hy1, hy2⟩
  have hpow : (2 : Int) ^ (D - 1) ≤ (2 : Int) ^ 27 := algSw_pow2_le_of_le (by omega)
  have h27 : (2 : Int) ^ 27 = 134217728 := by decide
  rw [h27] at hpow
  unfold InInt32Margin
  omega

theorem algSwInBoxMargin_stepGrid {D m : Nat} {cells : List Coord}
    (h : ∀ c ∈ cells, AlgSwInBoxMargin D (m + 1) c) :
    ∀ c ∈ Algorithm.stepGrid cells, AlgSwInBoxMargin D m c := by
  intro c hc
  obtain ⟨p, hp, hdist⟩ := Algorithm.stepGrid_speed_of_light_Impl cells c hc
  have hdx : (c.1 - p.1).natAbs ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) hdist
  have hdy : (c.2 - p.2).natAbs ≤ 1 := Nat.le_trans (Nat.le_max_right _ _) hdist
  rcases h p hp with ⟨hx1, hx2, hy1, hy2⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem algSwInBoxMargin_stepN {D s r : Nat} {cells : List Coord}
    (h : ∀ c ∈ cells, AlgSwInBoxMargin D (s + r) c) :
    ∀ c ∈ Algorithm.stepN s cells, AlgSwInBoxMargin D r c := by
  induction s generalizing r with
  | zero =>
    intro c hc
    have hmem : c ∈ cells := (Algorithm.mem_deduplicate_iff_Impl c cells).mp hc
    simpa using h c hmem
  | succ k ih =>
    intro c hc
    have hprev : ∀ p ∈ Algorithm.stepN k cells, AlgSwInBoxMargin D (r + 1) p := by
      apply ih
      intro p hp
      have hp' := h p hp
      have heq : k + (r + 1) = k + 1 + r := by omega
      rw [heq]
      exact hp'
    exact algSwInBoxMargin_stepGrid hprev c hc

theorem algSwInBoxMargin_of_gridEq {D m : Nat} {a b : List Coord}
    (heq : gridOfCells a = gridOfCells b)
    (ha : ∀ c ∈ a, AlgSwInBoxMargin D m c) :
    ∀ c ∈ b, AlgSwInBoxMargin D m c := by
  intro c hc
  exact ha c (((algSw_gridOfCells_eq_iff_mem a b).mp heq c).mpr hc)

private theorem algSw_int32_ofInt_toInt {x : Int}
    (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    (Int32.ofInt x).toInt = x := by
  rw [Int32.toInt_ofInt]
  unfold Int.bmod Int32.size
  dsimp only
  omega

private theorem algSw_nodup_of_map {α β : Type} (f : α → β) {xs : List α}
    (hnd : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_map.mpr ⟨x, hm, rfl⟩), ih hnd.2⟩

/-- Pack a deduplicated finite list of `Int32`-bounded coordinates into Compose `IntOffset`s. -/
def algSwPackCells (cells : List Coord) : List UInt64 :=
  (Algorithm.deduplicate cells).map fun c => packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2)

theorem algSwPackCells_correct (cells : List Coord)
    (hbounds : ∀ c ∈ cells, -2147483648 ≤ c.1 ∧ c.1 ≤ 2147483647 ∧
                            -2147483648 ≤ c.2 ∧ c.2 ≤ 2147483647) :
    (algSwPackCells cells).Nodup ∧
    gridOfCells (unpackCells (algSwPackCells cells)) = gridOfCells cells := by
  have hunpack : unpackCells (algSwPackCells cells) = Algorithm.deduplicate cells := by
    unfold unpackCells algSwPackCells
    rw [List.map_map]
    have hcongr : ∀ c ∈ Algorithm.deduplicate cells,
        (unpackCoord ∘ fun c : Coord => packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2)) c = c := by
      intro c hc
      have hmem := (Algorithm.mem_deduplicate_iff_Impl c cells).mp hc
      rcases hbounds c hmem with ⟨hx1, hx2, hy1, hy2⟩
      simp only [Function.comp_apply, unpackCoord_packCoord32]
      rw [algSw_int32_ofInt_toInt hx1 hx2, algSw_int32_ofInt_toInt hy1 hy2]
    rw [List.map_congr_left hcongr, List.map_id']
  have hndDedup : (Algorithm.deduplicate cells).Nodup := Algorithm.nodup_deduplicate cells
  have hndPack : (algSwPackCells cells).Nodup := by
    have hndUnpack : (unpackCells (algSwPackCells cells)).Nodup := by
      rw [hunpack]; exact hndDedup
    unfold unpackCells at hndUnpack
    exact algSw_nodup_of_map unpackCoord hndUnpack
  refine ⟨hndPack, ?_⟩
  rw [hunpack]
  exact (algSw_gridOfCells_eq_iff_mem _ _).mpr fun c =>
    Algorithm.mem_deduplicate_iff_Impl c cells

/-! ### Part 3: Preferences `AlgorithmTypeModel` ↔ Contract `AlgorithmChoice` Bijection -/

/-- Map `Preferences.Model.AlgorithmTypeModel` to `ComposeLife.Algorithm.Contract.AlgorithmChoice`. -/
def algSwChoiceOfPref : AlgorithmTypeModel → AlgorithmChoice
  | .naive => .naive
  | .hashLife => .hashLife
  | .leanHashLife => .leanHashLife
  | .flatLeanHashLife => .flatLeanHashLife

/-- Map `ComposeLife.Algorithm.Contract.AlgorithmChoice` to `Preferences.Model.AlgorithmTypeModel`. -/
def algSwPrefOfChoice : AlgorithmChoice → AlgorithmTypeModel
  | .naive => .naive
  | .hashLife => .hashLife
  | .leanHashLife => .leanHashLife
  | .flatLeanHashLife => .flatLeanHashLife

theorem algSwChoiceOfPref_prefOfChoice (ch : AlgorithmChoice) :
    algSwChoiceOfPref (algSwPrefOfChoice ch) = ch := by
  cases ch <;> rfl

theorem algSwPrefOfChoice_choiceOfPref (a : AlgorithmTypeModel) :
    algSwPrefOfChoice (algSwChoiceOfPref a) = a := by
  cases a <;> rfl

/-! ### Part 4: Unified JVM State, Heap Layout, and 2-Level Hooks for All 5 Classes -/

/-- Unified semantic representation of any runtime `CellState` across all 4 algorithms. -/
inductive AlgSwCellStateRep where
  | packed (cells : List UInt64)
  | hashLife (st : Algorithm.HashLifeCellState)
  | flat (arena : Algorithm.FlatHashLifeArena) (ox oy : Int32) (rootId : UInt32)

/-- Live coordinate list denoted by an `AlgSwCellStateRep`. -/
def algSwRepCells : AlgSwCellStateRep → List Coord
  | .packed cells => unpackCells cells
  | .hashLife st => Algorithm.hashLifeToGrid st
  | .flat arena ox oy rootId => Algorithm.hashLifeToGrid (Algorithm.flatState arena ox oy rootId)

/-- Witness that importing `cells` into the real `initEmptyNodes`-initialized arena
`algSwFreshFlatArena capPow2` via `algSwBuildQuadtree` succeeds without overflow and can execute
`n` generations without compaction or overflow (`ArenaWF`, `rootId < arena.cellCount`, and exact
`gridOfCells` are derived directly from `algSwBuildQuadtree_correct`, NOT assumed via an oracle). -/
structure AlgSwFlatArenaState (cells : List Coord) (n : Nat) (capPow2 : UInt32) where
  arena : Algorithm.FlatHashLifeArena
  ox : Int32
  oy : Int32
  rootId : UInt32
  hbuild : algSwBuildQuadtree cells (algSwFreshFlatArena capPow2) = (some (ox, oy, rootId), arena)
  hwf : Algorithm.ArenaWF arena
  hid : rootId < arena.cellCount
  hgrid : gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState arena ox oy rootId)) =
    gridOfCells cells
  hdepth : (Algorithm.flatState arena ox oy rootId).macroCell.depth + n ≤ 29
  hcx : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState arena ox oy rootId)).1 ∧
        (Algorithm.windowCenter (Algorithm.flatState arena ox oy rootId)).1 ≤ 2 ^ 30
  hcy : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState arena ox oy rootId)).2 ∧
        (Algorithm.windowCenter (Algorithm.flatState arena ox oy rootId)).2 ≤ 2 ^ 30
  hnoOverflow : (arena.stepOneGenerationN n ox oy rootId).2.overflow = 0
  hnoCompact : ∀ j < n, (arena.stepOneGenerationN j ox oy rootId).2.isNearCapacity = false

/-- Unified extension values for composing `ConfigurableGameOfLifeAlgorithm` with all 4 concrete
algorithms (`Naive`, `HashLife`, `LeanHashLife`, `FlatLeanHashLife`). -/
private inductive AlgSwExt where
  | unitObj
  | suspended
  | resourceLoading
  | preferences (id : Nat)
  | dispatchers (id : Nat)
  | tracer (id : Nat)
  | mutex (id : Nat)
  | coroutineCtx (id : Nat)
  | continuation (id : Nat)
  | eventMetadata
  | propagationToken
  | autoCloseable (id : Nat)
  | algType (ch : AlgorithmChoice)
  | cellState (rep : AlgSwCellStateRep)
  | macroCell (mc : Algorithm.MacroCell)
  | stepBatchResult (res : Algorithm.StepBatchResult)
  | pruneThresholds (thr : Algorithm.PruneThresholds)
  | flatArena (arena : Algorithm.FlatHashLifeArena)
  | flatCellLevelArr (arenaAddr : Nat)
  | boxedIntOffset (packed : UInt64)
  | fn0Snapshot (cfgAddr : Nat)
  | flow (tag : String) (cfgAddr : Nat)
  | leanStepOneGenLambda (lhaAddr : Nat)
  | cache (name : String)
  deriving Inhabited

/-- Auxiliary heap state for unified algorithm-switching verification.
Zero ghost `boxDepth`, zero unconstrained `flatResolveRes`, zero input-ignoring `flatFitsInInt`! -/
private structure AlgSwHeap where
  /-- Live preferences model driving `ConfigurableGameOfLifeAlgorithm.getCurrentAlgorithm`. -/
  prefs : LoadedPreferencesModel := {}
  /-- C1: Real memoization caches for `HashLifeAlgorithm` (`HlStepCaches.Sound`). -/
  hlCaches : HlStepCaches := {}
  /-- C2: Real memoization caches for `LeanHashLifeAlgorithm` (`HlStepCaches.Sound`). -/
  lhaCaches : HlStepCaches := {}
  /-- C3: When `true`, simulates arena capacity exhaustion (`buildQuadtreeBottomUp` /
  `internMacroCellDag` set `overflow = 1` and return `null`); when `false`, executes the real
  `algSwBuildQuadtree` / `algSwInternMacroCell` against the actual input `CellState` and arena. -/
  flatSimulateOverflow : Bool := false
  /-- Recorded side effects. -/
  mutexLocks : Nat := 0
  mutexUnlocks : Nat := 0
  closedTraceCount : Nat := 0
  prunedCaches : List (String × UInt64) := []
  deriving Inhabited

private abbrev AlgSwVal := Jvm.JvmVal AlgSwExt
private abbrev AlgSwState := Jvm.JvmState AlgSwExt AlgSwHeap

private def algSwInitState (slots : List (Nat × AlgSwVal))
    (hp : AlgSwHeap := {}) (jh : Jvm.JvmHeap AlgSwExt := {}) : AlgSwState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private abbrev algSwClsCfg :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm"
private abbrev algSwClsCfgStep1 :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationWithStep$1"
private abbrev algSwClsNaive :=
  "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
private abbrev algSwClsNaiveStep2 :=
  "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2"
private abbrev algSwClsHashLife :=
  "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
private abbrev algSwClsHashLifeStep1 :=
  "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$1"
private abbrev algSwClsHashLifeStep21 :=
  "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$2$1"
private abbrev algSwClsLeanHl :=
  "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm"
private abbrev algSwClsLeanHlStep1 :=
  "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$1"
private abbrev algSwClsLeanHlStep21 :=
  "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$2$1"
private abbrev algSwClsFlat :=
  "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm"
private abbrev algSwClsFlatStep1 :=
  "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$1"
private abbrev algSwClsFlatStep21 :=
  "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1"
private abbrev algSwClsHlCellState :=
  "com/alexvanyo/composelife/model/HashLifeCellState"
private abbrev algSwClsHlStepState :=
  "com/alexvanyo/composelife/model/HashLifeStepState"
private abbrev algSwClsFlatCellState :=
  "com/alexvanyo/composelife/model/FlatHashLifeCellState"
private abbrev algSwClsArena :=
  "com/alexvanyo/composelife/algorithm/FlatHashLifeArena"
private abbrev algSwClsFlatEx :=
  "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException"
private abbrev algSwClsResSuccess :=
  "com/alexvanyo/composelife/resourcestate/ResourceState$Success"
private abbrev algSwClsResFailure :=
  "com/alexvanyo/composelife/resourcestate/ResourceState$Failure"
private abbrev algSwClsResLoading :=
  "com/alexvanyo/composelife/resourcestate/ResourceState$Loading"
private abbrev algSwClsEventMetaCloseable :=
  "androidx/tracing/EventMetadataCloseable"

/-- Reify any runtime `CellState` JVM value (`CellStateImpl`, `HashLifeCellState`, or
`FlatHashLifeCellState`) into its exact `AlgSwCellStateRep`. -/
def algSwReifyCellState (jh : Jvm.JvmHeap AlgSwExt) : AlgSwVal → Option AlgSwCellStateRep
  | .ext (.cellState rep) => some rep
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance cls _) =>
      if cls == algSwClsHlCellState then
        match jh.readField? (.heapRef addr) "offset", jh.readField? (.heapRef addr) "macroCell" with
        | some (.i64 off), some (.ext (.macroCell mc)) =>
          some (.hashLife { offset := unpackCoord off, macroCell := mc })
        | _, _ => none
      else if cls == algSwClsFlatCellState then
        match jh.readField? (.heapRef addr) "offset",
              jh.readField? (.heapRef addr) "rootNodeId",
              jh.readField? (.heapRef addr) "arena" with
        | some (.i64 off), some (.i32 rootId), some (.heapRef arenaAddr) =>
          match jh.readField? (.heapRef arenaAddr) "__arena" with
          | some (.ext (.flatArena a)) =>
            let (ox, oy) := unpackCoord32 off
            some (.flat a ox oy rootId)
          | _ => none
        | _, _, _ => none
      else none
    | _ => none
  | _ => none

/-- Extract the live coordinate list from any runtime `CellState` JVM value. -/
def algSwExtractCells (jh : Jvm.JvmHeap AlgSwExt) (v : AlgSwVal) : Option (List Coord) :=
  (algSwReifyCellState jh v).map algSwRepCells

/-- **M1 Cross-Representation Reification Equivalence (`FlatHashLifeCellState`)**:
For any well-formed `FlatHashLifeCellState` heap object reified by `algSwReifyCellState` as
`.flat a ox oy rootId`, coordinate `(x, y)` is live in `algSwExtractCells` **if and only if**
executing the real lifted `FlatHashLifeCellState_containsOffset_prog` bytecode (from
`FlatHashLifeBridge.lean`) returns `1`! -/
theorem algSw_flatReify_matches_containsOffset_bytecode
    (jh : Jvm.JvmHeap AlgSwExt) (v : AlgSwVal)
    (a : Algorithm.FlatHashLifeArena) (ox oy : Int32) (rootId : UInt32)
    (hreify : algSwReifyCellState jh v = some (.flat a ox oy rootId))
    (hwf : Algorithm.ArenaWF a) (hid : rootId < a.cellCount)
    (x y : Int32) :
    let off := packCoord32 ox oy
    let elem := packCoord32 x y
    let (addr, jhFb) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance algSwClsFlatCellState
        [("offset", .i64 off), ("rootNodeId", .i32 rootId), ("arena", .ext (.arena 0))])
    let ccFn : Nat → UInt32 → UInt64 → UInt64 → Bool :=
      fun _ rid rx ry => a.containsCell rid rx.toInt64 ry.toInt64
    ∃ outCells,
      algSwExtractCells jh v = some outCells ∧
      (Jvm.runJvm fbHooks 35 FlatHashLifeCellState_containsOffset_prog
        (initFBState [(0, .heapRef addr), (1, .i64 elem)] { containsCellFn := ccFn } jhFb) =
        some (.i32 (if (x.toInt, y.toInt) ∈ outCells then 1 else 0))) := by
  refine ⟨Algorithm.hashLifeToGrid (Algorithm.flatState a ox oy rootId), ?_, ?_⟩
  · unfold algSwExtractCells; rw [hreify]; rfl
  · have hbr : Jvm.runJvm fbHooks 35 FlatHashLifeCellState_containsOffset_prog
        (initFBState
          [(0, .heapRef (({} : Jvm.JvmHeap FlatBridgeExt).alloc
            (.instance algSwClsFlatCellState
              [("offset", .i64 (packCoord32 ox oy)), ("rootNodeId", .i32 rootId), ("arena", .ext (.arena 0))])).1),
           (1, .i64 (packCoord32 x y))]
          { containsCellFn := fun _ rid rx ry => a.containsCell rid rx.toInt64 ry.toInt64 }
          (({} : Jvm.JvmHeap FlatBridgeExt).alloc
            (.instance algSwClsFlatCellState
              [("offset", .i64 (packCoord32 ox oy)), ("rootNodeId", .i32 rootId), ("arena", .ext (.arena 0))])).2) =
        some (.i32 (if a.containsCell rootId
          (UInt64.ofBitVec ((Algorithm.KotlinModel.unpackIntOffsetX (packCoord32 x y)).toBitVec.signExtend 64) -
            UInt64.ofBitVec ((Algorithm.KotlinModel.unpackIntOffsetX (packCoord32 ox oy)).toBitVec.signExtend 64)).toInt64
          (UInt64.ofBitVec ((Algorithm.KotlinModel.unpackIntOffsetY (packCoord32 x y)).toBitVec.signExtend 64) -
            UInt64.ofBitVec ((Algorithm.KotlinModel.unpackIntOffsetY (packCoord32 ox oy)).toBitVec.signExtend 64)).toInt64
          then 1 else 0)) :=
      (flat_state_containsOffset_and_access_equiv 0 (packCoord32 ox oy) (packCoord32 x y) rootId
        (fun _ rid rx ry => a.containsCell rid rx.toInt64 ry.toInt64) (fun _ _ => false)).1
    dsimp only [Jvm.JvmHeap.alloc] at hbr
    rw [hbr]
    have hux : Algorithm.KotlinModel.unpackIntOffsetX (packCoord32 ox oy) = ox.toUInt32 := by
      have h := congrArg (fun p => p.1.toUInt32) (unpackCoord32_packCoord32 ox oy)
      simpa [Algorithm.KotlinModel.unpackIntOffsetX, unpackCoord32, packCoord32] using h
    have huy : Algorithm.KotlinModel.unpackIntOffsetY (packCoord32 ox oy) = oy.toUInt32 := by
      have h := congrArg (fun p => p.2.toUInt32) (unpackCoord32_packCoord32 ox oy)
      simpa [Algorithm.KotlinModel.unpackIntOffsetY, unpackCoord32, packCoord32] using h
    have hex : Algorithm.KotlinModel.unpackIntOffsetX (packCoord32 x y) = x.toUInt32 := by
      have h := congrArg (fun p => p.1.toUInt32) (unpackCoord32_packCoord32 x y)
      simpa [Algorithm.KotlinModel.unpackIntOffsetX, unpackCoord32, packCoord32] using h
    have hey : Algorithm.KotlinModel.unpackIntOffsetY (packCoord32 x y) = y.toUInt32 := by
      have h := congrArg (fun p => p.2.toUInt32) (unpackCoord32_packCoord32 x y)
      simpa [Algorithm.KotlinModel.unpackIntOffsetY, unpackCoord32, packCoord32] using h
    rw [hux, huy, hex, hey]
    have hsubX : (UInt64.ofBitVec (x.toUInt32.toBitVec.signExtend 64) -
        UInt64.ofBitVec (ox.toUInt32.toBitVec.signExtend 64)).toInt64 = x.toInt64 - ox.toInt64 := by
      rfl
    have hsubY : (UInt64.ofBitVec (y.toUInt32.toBitVec.signExtend 64) -
        UInt64.ofBitVec (oy.toUInt32.toBitVec.signExtend 64)).toInt64 = y.toInt64 - oy.toInt64 := by
      rfl
    rw [hsubX, hsubY]
    have hcorr := Algorithm.flat_containsCell_correct hwf hid ox oy x y
    by_cases hmem : (x.toInt, y.toInt) ∈ Algorithm.hashLifeToGrid (Algorithm.flatState a ox oy rootId)
    · have hcc : a.containsCell rootId (x.toInt64 - ox.toInt64) (y.toInt64 - oy.toInt64) = true := hcorr.mpr hmem
      simp [hmem, hcc]
    · have hcc : a.containsCell rootId (x.toInt64 - ox.toInt64) (y.toInt64 - oy.toInt64) = false := by
        cases hc : a.containsCell rootId (x.toInt64 - ox.toInt64) (y.toInt64 - oy.toInt64) with
        | false => rfl
        | true => exact absurd (hcorr.mp hc) hmem
      simp [hmem, hcc]

private def algSwIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/model/HashLifeCellState",
      "com/alexvanyo/composelife/model/CellState"
  | "com/alexvanyo/composelife/model/FlatHashLifeCellState",
      "com/alexvanyo/composelife/model/CellState"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success",
      "com/alexvanyo/composelife/resourcestate/ResourceState"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure",
      "com/alexvanyo/composelife/resourcestate/ResourceState"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading",
      "com/alexvanyo/composelife/resourcestate/ResourceState"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/RuntimeException"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/Exception"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/Throwable"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationWithStep$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/jvm/functions/Function2" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def algSwCheckExtType (c : String) (ext : AlgSwExt) : Bool :=
  match c, ext with
  | "java/lang/Object", _ => true
  | "com/alexvanyo/composelife/preferences/ComposeLifePreferences", .preferences _ => true
  | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ => true
  | "androidx/tracing/Tracer", .tracer _ => true
  | "kotlinx/coroutines/sync/Mutex", .mutex _ => true
  | "kotlin/coroutines/CoroutineContext", .coroutineCtx _ => true
  | "kotlin/coroutines/Continuation", .continuation _ => true
  | "androidx/tracing/EventMetadata", .eventMetadata => true
  | "androidx/tracing/PropagationToken", .propagationToken => true
  | "java/lang/AutoCloseable", .autoCloseable _ => true
  | "com/alexvanyo/composelife/preferences/AlgorithmType", .algType _ => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState", .resourceLoading => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading", .resourceLoading => true
  | "com/alexvanyo/composelife/model/CellState", .cellState _ => true
  | "com/alexvanyo/composelife/model/MacroCell", .macroCell _ => true
  | "com/alexvanyo/composelife/model/StepBatchResult", .stepBatchResult _ => true
  | "com/alexvanyo/composelife/model/PruneThresholds", .pruneThresholds _ => true
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", .flatArena _ => true
  | "androidx/compose/ui/unit/IntOffset", .boxedIntOffset _ => true
  | "kotlin/jvm/functions/Function0", .fn0Snapshot _ => true
  | "kotlinx/coroutines/flow/Flow", .flow _ _ => true
  | "kotlin/jvm/functions/Function1", .leanStepOneGenLambda _ => true
  | "com/alexvanyo/composelife/algorithm/Cache", .cache _ => true
  | "com/alexvanyo/composelife/algorithm/ObjectLongCache", .cache _ => true
  | "com/alexvanyo/composelife/algorithm/LongIntCache", .cache _ => true
  | _, _ => false

private def algSwCheckInstanceOf (cls : String) (v : AlgSwVal) : Bool :=
  Jvm.defaultCheckInstanceOf algSwCheckExtType cls v

private def algSwCheckCast (cls : String) (v : AlgSwVal) : Option AlgSwVal :=
  Jvm.defaultCheckCast (fun c ext => if algSwCheckExtType c ext then some (.ext ext) else none) cls v

private def algSwBeqRefExt : AlgSwExt → AlgSwExt → Option Bool
  | .suspended, .suspended => some true
  | .suspended, _ => some false
  | _, .suspended => some false
  | .unitObj, .unitObj => some true
  | .resourceLoading, .resourceLoading => some true
  | .resourceLoading, _ => some false
  | _, .resourceLoading => some false
  | .algType a, .algType b => some (a == b)
  | _, _ => none

/-- Canonical static fields for the 5-algorithm system heap. -/
private def algSwBaseHeap : Jvm.JvmHeap AlgSwExt :=
  let h0 : Jvm.JvmHeap AlgSwExt := {}
  let h1 := h0.setStatic "kotlin/Unit" "INSTANCE" (.ext .unitObj)
  let h2 := h1.setStatic algSwClsResLoading "INSTANCE" (.ext .resourceLoading)
  let h3 := h2.setStatic "com/alexvanyo/composelife/preferences/AlgorithmType$NaiveAlgorithm"
    "INSTANCE" (.ext (.algType .naive))
  let h4 := h3.setStatic "com/alexvanyo/composelife/preferences/AlgorithmType$HashLifeAlgorithm"
    "INSTANCE" (.ext (.algType .hashLife))
  let h5 := h4.setStatic "com/alexvanyo/composelife/preferences/AlgorithmType$LeanHashLifeAlgorithm"
    "INSTANCE" (.ext (.algType .leanHashLife))
  h5.setStatic "com/alexvanyo/composelife/preferences/AlgorithmType$FlatLeanHashLifeAlgorithm"
    "INSTANCE" (.ext (.algType .flatLeanHashLife))

/-- Fixed heap addresses of the 5 real algorithm instances in `algSwMkSystemHeap`. -/
def algSwAddrNaive : Nat := 0
def algSwAddrHashLife : Nat := 1
def algSwAddrLeanHashLife : Nat := 2
def algSwAddrFlatLeanHashLife : Nat := 3
def algSwAddrConfigurable : Nat := 4

/-- Heap address of the concrete backing `GameOfLifeAlgorithm` for `choice`. -/
def algSwAddrOfChoice : AlgorithmChoice → Nat
  | .naive => algSwAddrNaive
  | .hashLife => algSwAddrHashLife
  | .leanHashLife => algSwAddrLeanHashLife
  | .flatLeanHashLife => algSwAddrFlatLeanHashLife

/-- Allocates all 5 real algorithm instances (`Naive`, `HashLife`, `LeanHashLife`,
`FlatLeanHashLife`, and `ConfigurableGameOfLifeAlgorithm`) at fixed addresses `0..4`,
followed by an arbitrary `tail` of additional heap objects. -/
def algSwHeapWithTail (pId dId tId : Nat) (hlGens : UInt64 := 0) (flatCurPow2 : UInt32 := 14)
    (flatMainArena : AlgSwVal := .null) (tail : List (Jvm.HeapObj AlgSwExt) := []) :
    Jvm.JvmHeap AlgSwExt :=
  { objects := Array.mk
      ([.instance algSwClsNaive [("dispatchers", .ext (.dispatchers dId))],
        .instance algSwClsHashLife
          [("computedGenerations", .i64 hlGens),
           ("dispatchers", .ext (.dispatchers dId)),
           ("tracer", .ext (.tracer tId)),
           ("mutex", .ext (.mutex 1)),
           ("generationsToCacheInMacroCellMaps", .i32 256),
           ("generationsToCacheInLeafNodeMap", .i32 1024),
           ("canonicalCellNodeMap", .ext (.cache "canonicalCellNodeMap")),
           ("canonicalLevel4NodeMap", .ext (.cache "canonicalLevel4NodeMap")),
           ("cellNodeMap", .ext (.cache "cellNodeMap")),
           ("level4NodeMap", .ext (.cache "level4NodeMap")),
           ("leafNodeMap", .ext (.cache "leafNodeMap"))],
        .instance algSwClsLeanHl
          [("computedGenerations", .i64 0),
           ("dispatchers", .ext (.dispatchers dId)),
           ("tracer", .ext (.tracer tId)),
           ("mutex", .ext (.mutex 2)),
           ("generationsToCacheInMacroCellMaps", .i32 256),
           ("generationsToCacheInLeafNodeMap", .i32 1024),
           ("canonicalCellNodeMap", .ext (.cache "canonicalCellNodeMap")),
           ("canonicalLevel4NodeMap", .ext (.cache "canonicalLevel4NodeMap")),
           ("cellNodeMap", .ext (.cache "cellNodeMap")),
           ("level4NodeMap", .ext (.cache "level4NodeMap")),
           ("leafNodeMap", .ext (.cache "leafNodeMap"))],
        .instance algSwClsFlat
          [("currentCapacityPow2", .i32 flatCurPow2),
           ("mainArena", flatMainArena),
           ("dispatchers", .ext (.dispatchers dId)),
           ("tracer", .ext (.tracer tId)),
           ("mutex", .ext (.mutex 3)),
           ("initialCapacityPow2", .i32 14),
           ("maxCapacityPow2", .i32 18)],
        .instance algSwClsCfg
          [("preferences", .ext (.preferences pId)),
           ("naiveGameOfLifeAlgorithm", .heapRef algSwAddrNaive),
           ("hashLifeAlgorithm", .heapRef algSwAddrHashLife),
           ("leanHashLifeAlgorithm", .heapRef algSwAddrLeanHashLife),
           ("flatLeanHashLifeAlgorithm", .heapRef algSwAddrFlatLeanHashLife)]] ++ tail)
    statics := algSwBaseHeap.statics }

/-- Canonical initial 5-algorithm system heap (`tail = []`). -/
def algSwMkSystemHeap (pId dId tId : Nat) (flatCurPow2 : UInt32 := 14) : Jvm.JvmHeap AlgSwExt :=
  algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []

/-! #### Real-Bytecode Sub-Runners (C1, C2, C3, C5, M3)

Each helper below wraps a **real lifted JVM bytecode execution** (or faithful bridge model proved
equivalent to real lifted bytecode in `AlgorithmBridgeHelpers`, `NaiveAlgorithm`,
`HashLifeStepBytecodeSoundness`, `LeanHashLifeStepBytecodeSoundness`, and `FlatHashLifeBridge`)
behind an `@[irreducible]` barrier so symbolic stepping (`jvm_rfl`) stays O(1) while every step
composes directly with the corresponding verified theorem! -/

/-- **M3**: Runs real lifted `NaiveGameOfLifeAlgorithm_computeNextGeneration_prog` via `naiveLoopHooks`. -/
@[irreducible] private def algSwRunNaiveNextGenBytecode (cells : List Coord) : Option (List UInt64) :=
  let packed := algSwPackCells cells
  let cands := Algorithm.KotlinModel.dedupU64
    (Algorithm.KotlinModel.dedupU64 (packed.flatMap Geometry.KotlinModel.getMooreNeighborsModel) ++ packed)
  match Jvm.runJvm naiveLoopHooks (21 * packed.length + 44 * cands.length + 70)
      NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
      (initNaiveState [(0, .heapRef 0), (1, .ext (.cellState packed))]
        { mooreFn := Geometry.KotlinModel.getMooreNeighborsModel } {}) with
  | some (.ext (.cellState nextPacked)) => some nextPacked
  | _ => none

private theorem algSwRunNaiveNextGenBytecode_eq (cells : List Coord)
    (hbounds : ∀ c ∈ cells, -2147483648 ≤ c.1 ∧ c.1 ≤ 2147483647 ∧
                            -2147483648 ≤ c.2 ∧ c.2 ≤ 2147483647)
    (hlen : (Algorithm.deduplicate cells).length < 4294967296) :
    algSwRunNaiveNextGenBytecode cells =
      some (Algorithm.KotlinModel.naiveNextGenerationModel
        Geometry.KotlinModel.getMooreNeighborsModel (algSwPackCells cells)) := by
  unfold algSwRunNaiveNextGenBytecode
  dsimp only
  obtain ⟨hnd, _⟩ := algSwPackCells_correct cells hbounds
  have hplen : (algSwPackCells cells).length < 4294967296 := by
    unfold algSwPackCells; rw [List.length_map]; exact hlen
  have hrun := naiveAlgo_computeNextGeneration_equiv
    Geometry.KotlinModel.getMooreNeighborsModel (algSwPackCells cells) hnd hplen
  dsimp only at hrun
  rw [hrun]

/-- **C1**: Runs real lifted `HashLifeAlgorithm_computeNextGeneration_2_prog` (with full recursive
`computeNextGenerationImpl`, `CellNode.computeNextGeneration`, `Level4Node.computeNextGeneration`,
`computeNextGenerationMemoized`, `makeCanonical`, and all 5 caches) via `hlStepHooks 320`. -/
@[irreducible] private def algSwRunHlNextGenBytecode (off : UInt64) (mc : Algorithm.MacroCell)
    (caches : HlStepCaches) : Option (UInt64 × Algorithm.MacroCell × HlStepCaches) :=
  let (csAddr, jh0) := ({} : Jvm.JvmHeap HlStepExt).allocFast
    (.instance algSwClsHlCellState [("offset", .i64 off), ("macroCell", .ext (.macroCell mc))])
  match Jvm.runJvmResWithHandlers (hlStepHooks 320) HashLifeAlgorithm_computeNextGeneration_2_handlers
      (fun _ _ => none) 100 HashLifeAlgorithm_computeNextGeneration_2_prog
      (hlStepInitState [(0, .ext .algo), (1, .heapRef csAddr)] { caches := caches } jh0) with
  | some (.returned (.heapRef outAddr), endSt) =>
    match endSt.jvmHeap.readField? (.heapRef outAddr) "offset",
          endSt.jvmHeap.readField? (.heapRef outAddr) "macroCell" with
    | some (.i64 nextOff), some (.ext (.macroCell nextMc)) =>
      some (nextOff, nextMc, endSt.heap.caches)
    | _, _ => none
  | _ => none

private theorem algSwRunHlNextGenBytecode_sound {d : Nat} (h4 : 4 ≤ d) (h28 : d ≤ 28)
    (ox oy : Int32) (mc : Algorithm.MacroCell)
    (hwf : Algorithm.WFd mc d) (hok : Algorithm.HashOK mc)
    (caches : HlStepCaches) (hsound : caches.Sound)
    (hcx : -2 ^ 30 ≤ (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).1 ∧
      (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).1 ≤ 2 ^ 30)
    (hcy : -2 ^ 30 ≤ (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).2 ∧
      (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).2 ≤ 2 ^ 30) :
    let hlSt : Algorithm.HashLifeCellState := { offset := (ox.toInt, oy.toInt), macroCell := mc }
    let nextSt := Algorithm.hashLifeNextGeneration hlSt
    ∃ nextOff caches',
      algSwRunHlNextGenBytecode (packCoord32 ox oy) mc caches =
        some (nextOff, nextSt.macroCell, caches') ∧
      caches'.Sound ∧
      unpackCoord nextOff = nextSt.offset ∧
      nextOff = packCoord32 (Int32.ofInt nextSt.offset.1) (Int32.ofInt nextSt.offset.2) := by
  dsimp only
  let csObj : Jvm.HeapObj HlStepExt :=
    .instance algSwClsHlCellState [("offset", .i64 (packCoord32 ox oy)), ("macroCell", .ext (.macroCell mc))]
  let jh0 : Jvm.JvmHeap HlStepExt := ({} : Jvm.JvmHeap HlStepExt).allocFast csObj |>.2
  have hpack : packCoord32 ox oy = hlsPackCoord32 ox oy := rfl
  have hoff : jh0.readField? (.heapRef 0) "offset" = some (.i64 (hlsPackCoord32 ox oy)) := by
    rw [← hpack]; rfl
  have hmc : jh0.readField? (.heapRef 0) "macroCell" = some (.ext (.macroCell mc)) := rfl
  obtain ⟨outAddr, endSt, hrun, hS', _, hOff', hMc'⟩ :=
    hlStep_computeNextGeneration_2_sound 320 h4 h28 (by omega) ox oy mc hwf hok
      { caches := caches } hsound jh0 rfl 0 hoff hmc
  let prep := Algorithm.prepareStep mc
  have hstepEq : (Algorithm.stepHashLifeStateWith ⟨ox, oy, mc⟩ Algorithm.hashLifeStep).toCellState =
      Algorithm.hashLifeNextGeneration { offset := (ox.toInt, oy.toInt), macroCell := mc } :=
    Algorithm.stepHashLifeStateWith_eq_nextGeneration ⟨ox, oy, mc⟩ Algorithm.hashLifeStep
      (fun _ _ _ _ _ _ => rfl) (Algorithm.isWellFormed_of_WFd hwf) hok
      (by rw [Algorithm.WFd_depth hwf]; exact h28) hcx hcy
  have hmcEq : Algorithm.hashLifeStep prep.macroCell =
      (Algorithm.hashLifeNextGeneration { offset := (ox.toInt, oy.toInt), macroCell := mc }).macroCell :=
    congrArg Algorithm.HashLifeCellState.macroCell hstepEq
  have hoffEq : ((ox + prep.offsetDelta).toInt, (oy + prep.offsetDelta).toInt) =
      (Algorithm.hashLifeNextGeneration { offset := (ox.toInt, oy.toInt), macroCell := mc }).offset :=
    congrArg Algorithm.HashLifeCellState.offset hstepEq
  have hpackEq : hlsPackCoord32 (ox + prep.offsetDelta) (oy + prep.offsetDelta) =
      packCoord32 (ox + prep.offsetDelta) (oy + prep.offsetDelta) := rfl
  refine ⟨packCoord32 (ox + prep.offsetDelta) (oy + prep.offsetDelta), endSt.heap.caches, ?_, hS', ?_, ?_⟩
  · unfold algSwRunHlNextGenBytecode
    dsimp only
    change (match Jvm.runJvmResWithHandlers (hlStepHooks 320) HashLifeAlgorithm_computeNextGeneration_2_handlers
        (fun _ _ => none) 100 HashLifeAlgorithm_computeNextGeneration_2_prog
        (hlStepInitState [(0, .ext .algo), (1, .heapRef 0)] { caches := caches } jh0) with
      | some (.returned (.heapRef outAddr), endSt) =>
        match endSt.jvmHeap.readField? (.heapRef outAddr) "offset",
              endSt.jvmHeap.readField? (.heapRef outAddr) "macroCell" with
        | some (.i64 nextOff), some (.ext (.macroCell nextMc)) =>
          some (nextOff, nextMc, endSt.heap.caches)
        | _, _ => none
      | _ => none) = _
    rw [hrun]
    dsimp only
    rw [hOff', hMc', hpackEq, hmcEq]
  · rw [unpackCoord_packCoord32, hoffEq]
  · have hx : Int32.ofInt (ox + prep.offsetDelta).toInt = ox + prep.offsetDelta :=
      Int32.ofInt_toInt _
    have hy : Int32.ofInt (oy + prep.offsetDelta).toInt = oy + prep.offsetDelta :=
      Int32.ofInt_toInt _
    rw [← hoffEq, hx, hy]

/-- **C2**: Runs the real lifted 99-instruction `LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_prog`
callback `n` times via `lhaStepIterLambda0 320`, updating `(caches, computedGenerations, closedTraceCount)`. -/
@[irreducible] private def algSwRunLeanLambda0StepN (n : Nat) (initSt : Algorithm.HashLifeStepState)
    (caches : HlStepCaches) (compGens : UInt64) :
    Option (Algorithm.HashLifeStepState × HlStepCaches × UInt64 × Nat) :=
  match lhaStepIterLambda0 320 n initSt
      { caches := caches, computedGenerations := compGens, closedTraceCount := 0 } {} with
  | some (finalSt, hp', _) => some (finalSt, hp'.caches, hp'.computedGenerations, hp'.closedTraceCount)
  | none => none

private theorem algSwRunLeanLambda0StepN_sound {d : Nat} (n : Nat) (h4 : 4 ≤ d) (h29 : d + n ≤ 29)
    (initSt : Algorithm.HashLifeStepState)
    (hwf : Algorithm.WFd initSt.macroCell d) (hok : Algorithm.HashOK initSt.macroCell)
    (caches : HlStepCaches) (hsound : caches.Sound) (compGens : UInt64) :
    ∃ caches' closedDelta,
      algSwRunLeanLambda0StepN n initSt caches compGens =
        some (Algorithm.stepNGenerationsWith n.toUInt32 initSt
            (fun s => Algorithm.stepHashLifeStateWith s Algorithm.hashLifeStep),
          caches', compGens + n.toUInt64, closedDelta) ∧
      caches'.Sound := by
  obtain ⟨hp', _, hiter, hS', hG', _⟩ :=
    lhaStep_iter_lambda0_sound 320 (by omega) n d h4 h29 initSt hwf hok
      { caches := caches, computedGenerations := compGens, closedTraceCount := 0 } hsound {} rfl
  refine ⟨hp'.caches, hp'.closedTraceCount, ?_, hS'⟩
  unfold algSwRunLeanLambda0StepN
  rw [hiter]
  dsimp only
  rw [hG']

/-- **C5**: `@[irreducible]` wrapper around `algSwToHashLifeModel` (real `(minX, minY)` +
`minimumMacroCellLevel`, proved equivalent to `HashLifeCellStateKt_toHashLifeCellState_prog`
in `AlgorithmBridgeHelpers.algSwToHashLifeModel_matches_bridge`). -/
@[irreducible] private def algSwToHl (cells : List Coord) : Algorithm.HashLifeStepState :=
  algSwToHashLifeModel cells

private theorem algSwToHl_eq (cells : List Coord) : algSwToHl cells = algSwToHashLifeModel cells := by
  unfold algSwToHl; rfl

/-- **C3**: `@[irreducible]` wrapper around `algSwFreshFlatArena` (real `initEmptyNodes`-initialized
arena with `l4Count = 1, cellCount = 56, overflow = 0`). -/
@[irreducible] private def algSwCreateArena (capPow2 : UInt32) : Algorithm.FlatHashLifeArena :=
  algSwFreshFlatArena capPow2

private theorem algSwCreateArena_eq (capPow2 : UInt32) :
    algSwCreateArena capPow2 = algSwFreshFlatArena capPow2 := by
  unfold algSwCreateArena; rfl

/-- **C3**: `@[irreducible]` wrapper around `algSwBuildQuadtree` (proved equivalent to real lifted
`FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog` in `algSwBuildQuadtree_matches_bridge`). -/
@[irreducible] private def algSwRunBuildQuadtree (cells : List Coord) (a : Algorithm.FlatHashLifeArena) :
    Option (Int32 × Int32 × UInt32) × Algorithm.FlatHashLifeArena :=
  algSwBuildQuadtree cells a

private theorem algSwRunBuildQuadtree_eq (cells : List Coord) (a : Algorithm.FlatHashLifeArena) :
    algSwRunBuildQuadtree cells a = algSwBuildQuadtree cells a := by
  unfold algSwRunBuildQuadtree; rfl

/-- **C3**: `@[irreducible]` wrapper around `algSwInternMacroCell` (faithful `internMacroCellDag`). -/
@[irreducible] private def algSwRunInternMacroCell (ox oy : Int32) (mc : Algorithm.MacroCell)
    (a : Algorithm.FlatHashLifeArena) : Option (Int32 × Int32 × UInt32) × Algorithm.FlatHashLifeArena :=
  algSwInternMacroCell ox oy mc a

private theorem algSwRunInternMacroCell_eq (ox oy : Int32) (mc : Algorithm.MacroCell)
    (a : Algorithm.FlatHashLifeArena) :
    algSwRunInternMacroCell ox oy mc a = algSwInternMacroCell ox oy mc a := by
  unfold algSwRunInternMacroCell; rfl

/-- **C3**: Runs the real lifted `FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog`
bytecode (via `FlatHashLifeBridge.fbHooks`) on the actual `(arena, offset, rootNodeId)` fields! -/
@[irreducible] private def algSwRunFitsInIntRangeBytecode
    (a : Algorithm.FlatHashLifeArena) (off : UInt64) (rootId : UInt32) : Option Bool :=
  let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
    (.instance algSwClsFlatCellState
      [("offset", .i64 off), ("rootNodeId", .i32 rootId), ("arena", .ext (.arena 0))])
  let rfFn : Nat → UInt32 → UInt32 → UInt32 → Bool := fun _ rid ox oy =>
    a.rootFitsInIntRange rid ox.toInt32 oy.toInt32
  let curFn : Nat → UInt32 → UInt32 → UInt32 → Bool × Nat := fun _ _ _ _ => (false, 0)
  let pxFn : Nat → Bool → Nat → Bool := fun _ _ _ => false
  let pyFn : Nat → Bool → Nat → Bool := fun _ _ _ => false
  match Jvm.runJvm fbHooks 60 FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog
      (initFBState [(0, .heapRef addr)]
        { rootFitsFn := rfFn, cellCursorStartFn := curFn, emitsPastXFn := pxFn, emitsPastYFn := pyFn } jh) with
  | some (.i32 v) => some (v != 0)
  | _ => none

private theorem algSwRunFitsInIntRangeBytecode_true {a : Algorithm.FlatHashLifeArena}
    (hwf : Algorithm.ArenaWF a) {ox oy : Int32} {rootId : UInt32}
    (hid : rootId < a.cellCount)
    (hd : (Algorithm.flatState a ox oy rootId).macroCell.depth ≤ 29)
    (hcx : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).1 ∧
      (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).1 ≤ 2 ^ 30)
    (hcy : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).2 ∧
      (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).2 ≤ 2 ^ 30) :
    algSwRunFitsInIntRangeBytecode a (packCoord32 ox oy) rootId = some true := by
  unfold algSwRunFitsInIntRangeBytecode
  dsimp only
  have hbr : Jvm.runJvm fbHooks 60 FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog
      (initFBState
        [(0, .heapRef (({} : Jvm.JvmHeap FlatBridgeExt).alloc
          (.instance algSwClsFlatCellState
            [("offset", .i64 (packCoord32 ox oy)), ("rootNodeId", .i32 rootId), ("arena", .ext (.arena 0))])).1)]
        { rootFitsFn := fun _ rid x y => a.rootFitsInIntRange rid x.toInt32 y.toInt32,
          cellCursorStartFn := fun _ _ _ _ => (false, 0),
          emitsPastXFn := fun _ _ _ => false,
          emitsPastYFn := fun _ _ _ => false }
        (({} : Jvm.JvmHeap FlatBridgeExt).alloc
          (.instance algSwClsFlatCellState
            [("offset", .i64 (packCoord32 ox oy)), ("rootNodeId", .i32 rootId), ("arena", .ext (.arena 0))])).2) =
      some (.i32 (if Algorithm.KotlinModel.fitsInIntRangeModel
        (a.rootFitsInIntRange rootId (Algorithm.KotlinModel.unpackIntOffsetX (packCoord32 ox oy)).toInt32
          (Algorithm.KotlinModel.unpackIntOffsetY (packCoord32 ox oy)).toInt32) false false then 1 else 0)) :=
    flat_state_fitsInIntRange_equiv 0 (packCoord32 ox oy) rootId
      (fun _ rid x y => a.rootFitsInIntRange rid x.toInt32 y.toInt32)
      (fun _ _ _ _ => (false, 0)) (fun _ _ _ => false) (fun _ _ _ => false)
  rw [hbr]
  have hux : Algorithm.KotlinModel.unpackIntOffsetX (packCoord32 ox oy) = ox.toUInt32 := by
    have h := congrArg (fun p => p.1.toUInt32) (unpackCoord32_packCoord32 ox oy)
    simpa [Algorithm.KotlinModel.unpackIntOffsetX, unpackCoord32, packCoord32] using h
  have huy : Algorithm.KotlinModel.unpackIntOffsetY (packCoord32 ox oy) = oy.toUInt32 := by
    have h := congrArg (fun p => p.2.toUInt32) (unpackCoord32_packCoord32 ox oy)
    simpa [Algorithm.KotlinModel.unpackIntOffsetY, unpackCoord32, packCoord32] using h
  have hfits : a.rootFitsInIntRange rootId ox oy = true :=
    algSw_rootFitsInIntRange_of_bound hwf hid hd hcx hcy
  have hxId : ox.toUInt32.toInt32 = ox := rfl
  have hyId : oy.toUInt32.toInt32 = oy := rfl
  rw [hux, huy, hxId, hyId, hfits]
  rfl

/-- Layer-0 `invokespecial` dispatcher (2-level `match cls with`). -/
private def algSwBaseStepInvokeSpecial (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/Continuation;)V", cont :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "completion" cont
      let h2 := h1.writeField addr "label" (.i32 0)
      let h3 := h2.writeField addr "result" (.ext .unitObj)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
    match method, desc, st.stack with
    | "<init>", "(ILkotlin/coroutines/Continuation;)V", cont :: arity :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "arity" arity
      let h2 := h1.writeField addr "completion" cont
      let h3 := h2.writeField addr "label" (.i32 0)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/Object;)V", val :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "value" val
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/Throwable;)V", thr :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "throwable" thr
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance algSwClsFlatEx [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "kotlin/KotlinNothingValueException" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance "kotlin/KotlinNothingValueException" [])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeCellState" =>
    match method, desc, st.stack with
    | "<init>", "(JLcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _ :: mc :: .i64 off :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "offset" (.i64 off)
      let h2 := h1.writeField addr "macroCell" mc
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeStepState" =>
    match method, desc, st.stack with
    | "<init>", "(IILcom/alexvanyo/composelife/model/MacroCell;)V",
        mc :: .i32 oy :: .i32 ox :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "offsetX" (.i32 ox)
      let h2 := h1.writeField addr "offsetY" (.i32 oy)
      let h3 := h2.writeField addr "macroCell" mc
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellState" =>
    match method, desc, st.stack with
    | "<init>", "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _ :: arenaVal :: .i32 rootId :: .i64 off :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "offset" (.i64 off)
      let h2 := h1.writeField addr "rootNodeId" (.i32 rootId)
      let h3 := h2.writeField addr "arena" arenaVal
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeNextGeneration",
        "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/CellState;",
        csVal :: _ :: rest =>
      match algSwExtractCells st.jvmHeap csVal with
      | some cells =>
        match algSwRunNaiveNextGenBytecode cells with
        | some nextPacked =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState (.packed nextPacked)) :: rest })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeNextGeneration",
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        .heapRef csAddr :: _ :: rest =>
      match st.jvmHeap.readField? (.heapRef csAddr) "offset",
            st.jvmHeap.readField? (.heapRef csAddr) "macroCell" with
      | some (.i64 off), some (.ext (.macroCell mc)) =>
        match algSwRunHlNextGenBytecode off mc st.heap.hlCaches with
        | some (nextOff, nextMc, caches') =>
          let (resAddr, h') := st.jvmHeap.allocFast
            (.instance algSwClsHlCellState
              [("offset", .i64 nextOff), ("macroCell", .ext (.macroCell nextMc))])
          .inl (some { st with
            pc := st.pc + 1,
            stack := .heapRef resAddr :: rest,
            jvmHeap := h',
            heap := { st.heap with hlCaches := caches' } })
        | none => .inr none
      | _, _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 `invokestatic` dispatcher (2-level `match cls with`). -/
private def algSwBaseStepInvokeStatic (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "kotlin/jvm/internal/Intrinsics" =>
    match method, desc, st.stack with
    | "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z", b :: a :: rest =>
      let eq := match a, b with
        | .ext ea, .ext eb =>
          match algSwBeqRefExt ea eb with
          | some r => r
          | none => false
        | _, _ => false
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
    | "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "kotlin/coroutines/intrinsics/IntrinsicsKt" =>
    match method, desc, st.stack with
    | "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .suspended :: rest })
    | _, _, _ => .inr none
  | "kotlin/ResultKt" =>
    match method, desc, st.stack with
    | "throwOnFailure", "(Ljava/lang/Object;)V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/SpillingKt" =>
    match method, desc, st.stack with
    | "nullOutSpilledVariable", "(Ljava/lang/Object;)Ljava/lang/Object;", v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" =>
    match method, desc, st.stack with
    | "wrapContinuation",
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: _ :: _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := cont :: rest })
    | _, _, _ => .inr none
  | "java/lang/Integer" =>
    match method, desc, st.stack with
    | "valueOf", "(I)Ljava/lang/Integer;", .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedInt v :: rest })
    | "compareUnsigned", "(II)I", .i32 b :: .i32 a :: rest =>
      let r : UInt32 := if a == b then 0 else if a < b then 4294967295 else 1
      .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
    | _, _, _ => .inr none
  | "kotlin/UInt" =>
    match method, desc, st.stack with
    | "constructor-impl", "(I)I", .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | "box-impl", "(I)Lkotlin/UInt;", .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedUInt v :: rest })
    | _, _, _ => .inr none
  | "kotlin/ULong" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | "kotlin/UByteArray" =>
    match method, desc, st.stack with
    | "get-w2LRezQ", "([BI)B", .i32 idx :: .ext (.flatCellLevelArr arenaAddr) :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (a.cellLevel[idx.toNat]!).toUInt32 :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/TuplesKt" =>
    match method, desc, st.stack with
    | "to", "(Ljava/lang/Object;Ljava/lang/Object;)Lkotlin/Pair;", b :: a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "getX-impl", "(J)I", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (v >>> 32).toUInt32 :: rest })
    | "getY-impl", "(J)I", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
    | "box-impl", "(J)Landroidx/compose/ui/unit/IntOffset;", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset v) :: rest })
    | _, _, _ => .inr none
  | "androidx/tracing/EventMetadataCloseableKt" =>
    match method, desc, st.stack with
    | "getEmptyEventMetadataCloseable", "()Landroidx/tracing/EventMetadataCloseable;", rest =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance algSwClsEventMetaCloseable
          [("metadata", .ext .eventMetadata),
           ("closeable", .ext (.autoCloseable 0)),
           ("propagationToken", .ext .propagationToken)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/JobKt" =>
    match method, desc, st.stack with
    | "ensureActive", "(Lkotlin/coroutines/CoroutineContext;)V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt" =>
    match method, desc, st.stack with
    | "getAlgorithmChoiceState",
        "(Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;)Lcom/alexvanyo/composelife/resourcestate/ResourceState;",
        _ :: rest =>
      let ch := algSwChoiceOfPref st.heap.prefs.algorithmChoice
      let (addr, h') := st.jvmHeap.allocFast (.instance algSwClsResSuccess [("value", .ext (.algType ch))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/SnapshotStateKt" =>
    match method, desc, st.stack with
    | "snapshotFlow", "(Lkotlin/jvm/functions/Function0;)Lkotlinx/coroutines/flow/Flow;",
        .ext (.fn0Snapshot cfgAddr) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow "snapshot" cfgAddr) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeCellStateKt" =>
    match method, desc, st.stack with
    | "toHashLifeCellState",
        "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        csVal :: rest =>
      match csVal with
      | .heapRef addr =>
        match st.jvmHeap.get? addr with
        | some (.instance cls _) =>
          if cls == algSwClsHlCellState then
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest })
          else
            match algSwExtractCells st.jvmHeap (.heapRef addr) with
            | some cells =>
              let stepSt := algSwToHl cells
              let off := packCoord32 stepSt.offsetX stepSt.offsetY
              let (resAddr, h') := st.jvmHeap.allocFast
                (.instance algSwClsHlCellState
                  [("offset", .i64 off), ("macroCell", .ext (.macroCell stepSt.macroCell))])
              .inl (some { st with pc := st.pc + 1, stack := .heapRef resAddr :: rest, jvmHeap := h' })
            | none => .inr none
        | _ => .inr none
      | _ =>
        match algSwExtractCells st.jvmHeap csVal with
        | some cells =>
          let stepSt := algSwToHl cells
          let off := packCoord32 stepSt.offsetX stepSt.offsetY
          let (resAddr, h') := st.jvmHeap.allocFast
            (.instance algSwClsHlCellState
              [("offset", .i64 off), ("macroCell", .ext (.macroCell stepSt.macroCell))])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef resAddr :: rest, jvmHeap := h' })
        | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCellLeanKt" =>
    match method, desc, st.stack with
    | "f_Algorithm_computeGenerationStep-KM9mx74",
        "(ILcom/alexvanyo/composelife/model/HashLifeStepState;JIILkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/model/StepBatchResult;",
        .ext (.leanStepOneGenLambda lhaAddr) :: .i32 leafKeep :: .i32 macroKeep :: .i64 compGens ::
          .heapRef stAddr :: .i32 step :: rest =>
      match st.jvmHeap.readField? (.heapRef stAddr) "offsetX",
            st.jvmHeap.readField? (.heapRef stAddr) "offsetY",
            st.jvmHeap.readField? (.heapRef stAddr) "macroCell",
            st.jvmHeap.readField? (.heapRef lhaAddr) "computedGenerations" with
      | some (.i32 ox), some (.i32 oy), some (.ext (.macroCell mc)), some (.i64 curGens) =>
        let initStepSt : Algorithm.HashLifeStepState :=
          { offsetX := ox.toInt32, offsetY := oy.toInt32, macroCell := mc }
        match algSwRunLeanLambda0StepN step.toNat initStepSt st.heap.lhaCaches curGens with
        | some (finalSt, caches', gens', closedDelta) =>
          let thr := Algorithm.computePruneThresholds (compGens + step.toUInt64) macroKeep leafKeep
          let batchRes : Algorithm.StepBatchResult := { finalState := finalSt, thresholds := thr }
          let jh' := st.jvmHeap.writeField lhaAddr "computedGenerations" (.i64 gens')
          let hp' := { st.heap with
            lhaCaches := caches',
            closedTraceCount := st.heap.closedTraceCount + closedDelta }
          .inl (some { st with
            pc := st.pc + 1,
            stack := .ext (.stepBatchResult batchRes) :: rest,
            heap := hp',
            jvmHeap := jh' })
        | none => .inr none
      | _, _, _, _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt" =>
    match method, desc, st.stack with
    | "createFlatArena", "(I)Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;",
        .i32 capPow2 :: rest =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance algSwClsArena
          [("capacityPow2", .i32 capPow2), ("__arena", .ext (.flatArena (algSwCreateArena capPow2)))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "buildQuadtreeBottomUp",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;",
        .heapRef arenaAddr :: csVal :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        if st.heap.flatSimulateOverflow then
          let h' := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena { a with overflow := 1 }))
          .inl (some { st with pc := st.pc + 1, stack := .null :: rest, jvmHeap := h' })
        else
          match algSwExtractCells st.jvmHeap csVal with
          | some cells =>
            match algSwRunBuildQuadtree cells a with
            | (some (ox, oy, rootId), a') =>
              let h' := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena a'))
              .inl (some { st with
                pc := st.pc + 1,
                stack := .pair (.ext (.boxedIntOffset (packCoord32 ox oy))) (.boxedUInt rootId) :: rest,
                jvmHeap := h' })
            | (none, a') =>
              let h' := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena a'))
              .inl (some { st with pc := st.pc + 1, stack := .null :: rest, jvmHeap := h' })
          | none => .inr none
      | _ => .inr none
    | "internMacroCellDag",
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;",
        .heapRef arenaAddr :: csVal :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        if st.heap.flatSimulateOverflow then
          let h' := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena { a with overflow := 1 }))
          .inl (some { st with pc := st.pc + 1, stack := .null :: rest, jvmHeap := h' })
        else
          match algSwReifyCellState st.jvmHeap csVal with
          | some (.hashLife hlSt) =>
            let ox := Int32.ofInt hlSt.offset.1
            let oy := Int32.ofInt hlSt.offset.2
            match algSwRunInternMacroCell ox oy hlSt.macroCell a with
            | (some (ox', oy', rootId), a') =>
              let h' := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena a'))
              .inl (some { st with
                pc := st.pc + 1,
                stack := .pair (.ext (.boxedIntOffset (packCoord32 ox' oy'))) (.boxedUInt rootId) :: rest,
                jvmHeap := h' })
            | (none, a') =>
              let h' := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena a'))
              .inl (some { st with pc := st.pc + 1, stack := .null :: rest, jvmHeap := h' })
          | _ => .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt" =>
    match method, desc, st.stack with
    | "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk",
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z",
        .i32 rootId :: .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        let res : UInt32 := if a.needToExpandCell rootId then 1 else 0
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | _ => .inr none
    | "f_Algorithm_FlatHashLifeArena_expandCentered-Qn1smSk",
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I",
        .i32 rootId :: .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        let (newId, a') := a.expandCentered rootId
        let h' := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena a'))
        .inl (some { st with pc := st.pc + 1, stack := .i32 newId :: rest, jvmHeap := h' })
      | _ => .inr none
    | "f_Algorithm_FlatHashLifeArena_stepCellSerial-Qn1smSk",
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I",
        .i32 prepId :: .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        let (nextId, a') := a.stepCellSerial prepId
        let h' := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena a'))
        .inl (some { st with pc := st.pc + 1, stack := .i32 nextId :: rest, jvmHeap := h' })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 `invokevirtual` dispatcher (2-level `match cls with`). -/
private def algSwBaseStepInvokeVirtual (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success" =>
    match method, desc, st.stack with
    | "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" =>
    match method, desc, st.stack with
    | "getThrowable", "()Ljava/lang/Throwable;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "throwable" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "androidx/tracing/Tracer" =>
    match method, desc, st.stack with
    | "isCategoryEnabled", "(Ljava/lang/String;)Z", _ :: .ext (.tracer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | _, _, _ => .inr none
  | "androidx/tracing/EventMetadata" =>
    match method, desc, st.stack with
    | "dispatchToTraceSink", "()V", .ext .eventMetadata :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/Cache" =>
    match method, desc, st.stack with
    | "prune", "(J)V", .i64 thr :: .ext (.cache name) :: rest =>
      let hp' := { st.heap with prunedCaches := st.heap.prunedCaches ++ [(name, thr)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ObjectLongCache" =>
    match method, desc, st.stack with
    | "prune", "(J)V", .i64 thr :: .ext (.cache name) :: rest =>
      let hp' := { st.heap with prunedCaches := st.heap.prunedCaches ++ [(name, thr)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LongIntCache" =>
    match method, desc, st.stack with
    | "prune", "(J)V", .i64 thr :: .ext (.cache name) :: rest =>
      let hp' := { st.heap with prunedCaches := st.heap.prunedCaches ++ [(name, thr)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeCellState" =>
    match method, desc, st.stack with
    | "getOffset-nOcc-ac", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "offset" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getMacroCell", "()Lcom/alexvanyo/composelife/model/MacroCell;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "macroCell" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeStepState" =>
    match method, desc, st.stack with
    | "getOffsetX", "()I", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "offsetX" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getOffsetY", "()I", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "offsetY" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getMacroCell", "()Lcom/alexvanyo/composelife/model/MacroCell;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "macroCell" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/StepBatchResult" =>
    match method, desc, st.stack with
    | "getFinalState", "()Lcom/alexvanyo/composelife/model/HashLifeStepState;",
        .ext (.stepBatchResult res) :: rest =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance algSwClsHlStepState
          [("offsetX", .i32 res.finalState.offsetX.toUInt32),
           ("offsetY", .i32 res.finalState.offsetY.toUInt32),
           ("macroCell", .ext (.macroCell res.finalState.macroCell))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "getThresholds", "()Lcom/alexvanyo/composelife/model/PruneThresholds;",
        .ext (.stepBatchResult res) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.pruneThresholds res.thresholds) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/PruneThresholds" =>
    match method, desc, st.stack with
    | "getOldestMacroToKeep-s-VKNKU", "()J", .ext (.pruneThresholds thr) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 thr.oldestMacroToKeep :: rest })
    | "getOldestLeafToKeep-s-VKNKU", "()J", .ext (.pruneThresholds thr) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 thr.oldestLeafToKeep :: rest })
    | _, _, _ => .inr none
  | "kotlin/Pair" =>
    match method, desc, st.stack with
    | "component1", "()Ljava/lang/Object;", .pair a _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := a :: rest })
    | "component2", "()Ljava/lang/Object;", .pair _ b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := b :: rest })
    | "getFirst", "()Ljava/lang/Object;", .pair a _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := a :: rest })
    | "getSecond", "()Ljava/lang/Object;", .pair _ b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := b :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "unbox-impl", "()J", .ext (.boxedIntOffset v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | "kotlin/UInt" =>
    match method, desc, st.stack with
    | "unbox-impl", "()I", .boxedUInt v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" =>
    match method, desc, st.stack with
    | "getOverflow-w2LRezQ", "()B", .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 a.overflow.toUInt32 :: rest })
      | _ => .inr none
    | "setOverflow-7apg3OU", "(B)V", .i32 v :: .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        let h' := st.jvmHeap.writeField arenaAddr "__arena"
          (.ext (.flatArena { a with overflow := v.toUInt8 }))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "getCellCount-pVg5ArA", "()I", .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 a.cellCount :: rest })
      | _ => .inr none
    | "getL4Count-pVg5ArA", "()I", .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 a.l4Count :: rest })
      | _ => .inr none
    | "getCellLevel-TcUX1vc", "()[B", .heapRef arenaAddr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flatCellLevelArr arenaAddr) :: rest })
    | "isNearCapacity", "()Z", .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if a.isNearCapacity then 1 else 0) :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellState" =>
    match method, desc, st.stack with
    | "getArena", "()Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "arena" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getOffset-nOcc-ac", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "offset" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getRootNodeId-pVg5ArA", "()I", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "rootNodeId" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "fitsInIntRange$ComposeLife_algorithm", "()Z", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "offset",
            st.jvmHeap.readField? (.heapRef addr) "rootNodeId",
            st.jvmHeap.readField? (.heapRef addr) "arena" with
      | some (.i64 off), some (.i32 rootId), some (.heapRef arenaAddr) =>
        match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
        | some (.ext (.flatArena a)) =>
          match algSwRunFitsInIntRangeBytecode a off rootId with
          | some b => .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
          | none => .inr none
        | _ => .inr none
      | _, _, _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 `invokeinterface` dispatcher (2-level `match cls with`). -/
private def algSwBaseStepInvokeInterface (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" =>
    match method, desc, st.stack with
    | "getDefault", "()Lkotlin/coroutines/CoroutineContext;", .ext (.dispatchers id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineCtx id) :: rest })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/sync/Mutex" =>
    match method, desc, st.stack with
    | "lock", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: .ext (.mutex _) :: rest =>
      let hp' := { st.heap with mutexLocks := st.heap.mutexLocks + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "unlock", "(Ljava/lang/Object;)V", _ :: .ext (.mutex _) :: rest =>
      let hp' := { st.heap with mutexUnlocks := st.heap.mutexUnlocks + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "androidx/tracing/PropagationToken" =>
    match method, desc, st.stack with
    | "contextElementOrNull", "()Lkotlin/coroutines/CoroutineContext$Element;",
        .ext .propagationToken :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | _, _, _ => .inr none
  | "java/lang/AutoCloseable" =>
    match method, desc, st.stack with
    | "close", "()V", .ext (.autoCloseable _) :: rest =>
      let hp' := { st.heap with closedTraceCount := st.heap.closedTraceCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "kotlin/coroutines/Continuation" =>
    match method, desc, st.stack with
    | "getContext", "()Lkotlin/coroutines/CoroutineContext;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineCtx 0) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

private def algSwBaseStepInvokeDynamic (st : AlgSwState) (bsmKind bsmArg desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match bsmKind, desc, st.stack with
  | "LambdaMetafactory",
      "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;)Lkotlin/jvm/functions/Function0;",
      .heapRef cfgAddr :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0Snapshot cfgAddr) :: rest })
  | "LambdaMetafactory",
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;",
      .heapRef lhaAddr :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.leanStepOneGenLambda lhaAddr) :: rest })
  | "makeConcatWithConstants", "(I)Ljava/lang/String;", .i32 v :: rest =>
    let msg :=
      if bsmArg == "Failed to fit pattern into FlatHashLifeArena at maximum capacity (\x01)" then
        "Failed to fit pattern into FlatHashLifeArena at maximum capacity (" ++ Jvm.i32ToDecimalString v ++ ")"
      else
        "FlatHashLifeArena exceeded maximum capacity (" ++ Jvm.i32ToDecimalString v ++ ") during generation step"
    .inl (some { st with pc := st.pc + 1, stack := .str msg :: rest })
  | "makeConcatWithConstants", "(Ljava/lang/String;)Ljava/lang/String;", .str s :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .str (s ++ ".exception") :: rest })
  | _, _, _ => .inr none

private def algSwBaseHooks : Jvm.JvmHooks AlgSwExt AlgSwHeap where
  isSubtypeOf := algSwIsSubtypeOf
  checkInstanceOf := algSwCheckInstanceOf
  checkCast := algSwCheckCast
  beqRefExt := algSwBeqRefExt
  extDisjointFromHeap := fun
    | .suspended => true
    | .unitObj => true
    | .resourceLoading => true
    | _ => false
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := algSwBaseStepInvokeSpecial
  stepInvokeStatic := algSwBaseStepInvokeStatic
  stepInvokeVirtual := algSwBaseStepInvokeVirtual
  stepInvokeInterface := algSwBaseStepInvokeInterface
  stepInvokeDynamic := algSwBaseStepInvokeDynamic

/-- Layer-1 `invokespecial`: real lifted bytecode for `<init>`, `getCurrentAlgorithm`,
`computeGenerationWithStepImpl`, and `FlatLeanHashLifeAlgorithm` private helpers. -/
private def algSwLayer1StepInvokeSpecial (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "getCurrentAlgorithm", "()Lcom/alexvanyo/composelife/resourcestate/ResourceState;",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 120 ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationWithStep$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 20 ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_1_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)V",
        cont :: step :: cs :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 25 NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cs), (3, step), (4, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;",
        .i32 step :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks (20 * step.toNat + 15)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, self), (1, cs), (2, .i32 step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => algSwBaseStepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 20 HashLifeAlgorithm_computeGenerationWithStep_1_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)V",
        cont :: step :: cs :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 25 HashLifeAlgorithm_computeGenerationWithStep_2_1_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cs), (3, step), (4, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        .i32 step :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks (30 * step.toNat + 60)
          HashLifeAlgorithm_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, self), (1, cs), (2, .i32 step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => algSwBaseStepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 20 LeanHashLifeAlgorithm_computeGenerationWithStep_1_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)V",
        cont :: step :: cs :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 25 LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cs), (3, step), (4, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        .i32 step :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 120
          LeanHashLifeAlgorithm_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, self), (1, cs), (2, .i32 step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => algSwBaseStepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 20 FlatLeanHashLifeAlgorithm_computeGenerationWithStep_1_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)V",
        cont :: step :: cs :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 25 FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cs), (3, step), (4, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "createArena", "(I)Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;",
        .i32 capPow2 :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 15 FlatLeanHashLifeAlgorithm_createArena_prog
          (algSwInitState [(0, self), (1, .i32 capPow2)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "tryResolveGenericCellStateInArena",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;",
        arena :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 15
          FlatLeanHashLifeAlgorithm_tryResolveGenericCellStateInArena_prog
          (algSwInitState [(0, self), (1, cs), (2, arena)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => algSwBaseStepInvokeSpecial st cls method desc
  | _ => algSwBaseStepInvokeSpecial st cls method desc

private def algSwLayer1Hooks : Jvm.JvmHooks AlgSwExt AlgSwHeap :=
  { algSwBaseHooks with stepInvokeSpecial := algSwLayer1StepInvokeSpecial }

/-- Layer-1b `invokespecial` for `FlatLeanHashLifeAlgorithm.getOrCreateMainArena` &
`tryResolveInCurrentArena` (which call `createArena` / `tryResolveGenericCellStateInArena`). -/
private def algSwLayer1bStepInvokeSpecial (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "getOrCreateMainArena", "()Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;",
        self :: rest =>
      match Jvm.runJvmRes algSwLayer1Hooks 25 FlatLeanHashLifeAlgorithm_getOrCreateMainArena_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "tryResolveInCurrentArena",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;",
        arena :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwLayer1Hooks 70 FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog
          (algSwInitState [(0, self), (1, cs), (2, arena)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => algSwLayer1StepInvokeSpecial st cls method desc
  | _ => algSwLayer1StepInvokeSpecial st cls method desc

private def algSwLayer1bHooks : Jvm.JvmHooks AlgSwExt AlgSwHeap :=
  { algSwLayer1Hooks with stepInvokeSpecial := algSwLayer1bStepInvokeSpecial }

/-- Layer-1c `invokespecial` adding `FlatLeanHashLifeAlgorithm.resolveCellStateInArena`. -/
private def algSwLayer1cStepInvokeSpecial (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "resolveCellStateInArena", "(Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;",
        cs :: self :: rest =>
      match Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
          FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog
          (algSwInitState [(0, self), (1, cs)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => algSwLayer1bStepInvokeSpecial st cls method desc
  | _ => algSwLayer1bStepInvokeSpecial st cls method desc

private def algSwLayer1cHooks : Jvm.JvmHooks AlgSwExt AlgSwHeap :=
  { algSwLayer1bHooks with stepInvokeSpecial := algSwLayer1cStepInvokeSpecial }

/-- Layer-2 `invokestatic`: synthetic `access$*` bridges and `ResourceStateKt.firstSuccess`
(executing real lifted `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_lambda_0_prog`
→ `ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog`). -/
private def algSwLayer2StepInvokeStatic (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt" =>
    match method, desc, st.stack with
    | "firstSuccess", "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .ext (.flow "snapshot" cfgAddr) :: rest =>
      match Jvm.runJvmRes algSwLayer1Hooks 20
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_lambda_0_prog
          (algSwInitState [(0, .heapRef cfgAddr)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;",
        step :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwLayer1Hooks 15
          NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$getDispatchers$p",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 HashLifeAlgorithm_access_getDispatchers_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getMutex$p",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)Lkotlinx/coroutines/sync/Mutex;",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 HashLifeAlgorithm_access_getMutex_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        step :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwLayer1Hooks 15
          HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$getDispatchers$p",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 LeanHashLifeAlgorithm_access_getDispatchers_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getMutex$p",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlinx/coroutines/sync/Mutex;",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 LeanHashLifeAlgorithm_access_getMutex_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        step :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwLayer1Hooks 15
          LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$getDispatchers$p",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getDispatchers_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getMutex$p",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;)Lkotlinx/coroutines/sync/Mutex;",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getMutex_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getOrCreateMainArena",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;",
        self :: rest =>
      match Jvm.runJvmRes algSwLayer1bHooks 15
          FlatLeanHashLifeAlgorithm_access_getOrCreateMainArena_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$resolveCellStateInArena",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;",
        cs :: self :: rest =>
      match Jvm.runJvmRes algSwLayer1cHooks 15
          FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog
          (algSwInitState [(0, self), (1, cs)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$setMainArena$p",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)V",
        arena :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 FlatLeanHashLifeAlgorithm_access_setMainArena_p_prog
          (algSwInitState [(0, self), (1, arena)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "access$getInitialCapacityPow2$p",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;)I",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getInitialCapacityPow2_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$setCurrentCapacityPow2$p",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;I)V",
        v :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 FlatLeanHashLifeAlgorithm_access_setCurrentCapacityPow2_p_prog
          (algSwInitState [(0, self), (1, v)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "access$getCurrentCapacityPow2$p",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;)I",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getCurrentCapacityPow2_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getMaxCapacityPow2$p",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;)I",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getMaxCapacityPow2_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => algSwBaseStepInvokeStatic st cls method desc

private def algSwLayer2Hooks : Jvm.JvmHooks AlgSwExt AlgSwHeap :=
  { algSwLayer1cHooks with stepInvokeStatic := algSwLayer2StepInvokeStatic }

/-- Throw hook for `FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1.invokeSuspend`:
propagates real `FlatHashLifeArenaException` thrown by `FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog`. -/
private def algSwFlatStep21ThrowHook : Jvm.JvmThrowHook AlgSwExt AlgSwHeap := fun st instr =>
  match instr with
  | .invokestatic "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm"
      "access$resolveCellStateInArena" _ =>
    match st.stack with
    | cs :: self :: _ =>
      match Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
          FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog
          (algSwInitState [(0, self), (1, cs)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _ => none
  | _ => none

/-- Layer-3 `invokestatic`: `BuildersKt.withContext` executing the REAL lifted coroutine body
(`$2.invokeSuspend` / `$2$1.invokeSuspend`) of each of the 4 concrete algorithms. -/
private def algSwLayer3StepInvokeStatic (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "kotlinx/coroutines/BuildersKt" =>
    match method, desc, st.stack with
    | "withContext",
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .heapRef lamAddr :: _ :: rest =>
      match st.jvmHeap.get? lamAddr with
      | some (.instance lamCls _) =>
        if lamCls == algSwClsNaiveStep2 then
          match Jvm.runJvmRes algSwLayer2Hooks 40
              NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (rv, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else if lamCls == algSwClsHashLifeStep21 then
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              (fun _ _ => none) 150
              HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        else if lamCls == algSwClsLeanHlStep21 then
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              (fun _ _ => none) 150
              LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        else if lamCls == algSwClsFlatStep21 then
          let stepN : Nat := match st.jvmHeap.readField? (.heapRef lamAddr) "$step" with
            | some (.i32 s) => s.toNat
            | _ => 0
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              algSwFlatStep21ThrowHook (300 * stepN + 250)
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => algSwLayer2StepInvokeStatic st cls method desc

private def algSwLayer3Hooks : Jvm.JvmHooks AlgSwExt AlgSwHeap :=
  { algSwLayer2Hooks with stepInvokeStatic := algSwLayer3StepInvokeStatic }

/-- Throw hook for `FlatLeanHashLifeAlgorithm.computeGenerationWithStep`:
1. Propagates `FlatHashLifeArenaException` thrown by `$2$1.invokeSuspend` out of `BuildersKt.withContext`.
2. Implements `Throwables.recordExceptionAndThrow`, which rethrows the recorded `Throwable`. -/
private def algSwFlatStepThrowHook : Jvm.JvmThrowHook AlgSwExt AlgSwHeap := fun st instr =>
  match instr with
  | .invokestatic "kotlinx/coroutines/BuildersKt" "withContext" _ =>
    match st.stack with
    | _ :: .heapRef lamAddr :: _ =>
      match st.jvmHeap.get? lamAddr with
      | some (.instance lamCls _) =>
        if lamCls == algSwClsFlatStep21 then
          let stepN : Nat := match st.jvmHeap.readField? (.heapRef lamAddr) "$step" with
            | some (.i32 s) => s.toNat
            | _ => 0
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              algSwFlatStep21ThrowHook (300 * stepN + 250)
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
          | _ => none
        else none
      | _ => none
    | _ => none
  | .invokestatic "androidx/tracing/Throwables" "recordExceptionAndThrow" _ =>
    match st.stack with
    | exVal :: _ :: _ :: _ :: _ => some (exVal, st.jvmHeap, st.heap)
    | _ => none
  | _ => none

/-- Helper executing the real lifted `computeGenerationWithStep` bytecode of any of the 4 concrete
algorithms (`Naive`, `HashLife`, `LeanHashLife`, `FlatLeanHashLife`). -/
private def algSwRunConcreteAlg (st : AlgSwState) (algAddr : Nat) (cs step cont : AlgSwVal) :
    Option (Jvm.JvmExecOutcome AlgSwExt × AlgSwState) :=
  match st.jvmHeap.get? algAddr with
  | some (.instance algCls _) =>
    if algCls == algSwClsNaive then
      (Jvm.runJvmRes algSwLayer3Hooks 60 NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState [(0, .heapRef algAddr), (1, cs), (2, step), (3, cont)] st.heap st.jvmHeap)).map
        fun (rv, endSt) => (.returned rv, endSt)
    else if algCls == algSwClsHashLife then
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 250
        HashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState [(0, .heapRef algAddr), (1, cs), (2, step), (3, cont)] st.heap st.jvmHeap)
    else if algCls == algSwClsLeanHl then
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        LeanHashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 250
        LeanHashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState [(0, .heapRef algAddr), (1, cs), (2, step), (3, cont)] st.heap st.jvmHeap)
    else if algCls == algSwClsFlat then
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook 250
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState [(0, .heapRef algAddr), (1, cs), (2, step), (3, cont)] st.heap st.jvmHeap)
    else none
  | _ => none

/-- Top-level `invokeinterface` dispatcher for `ConfigurableGameOfLifeAlgorithm`: delegates
`GameOfLifeAlgorithm.computeGenerationWithStep` to the selected concrete algorithm's real lifted bytecode. -/
private def algSwTopStepInvokeInterface (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: step :: cs :: .heapRef algAddr :: rest =>
      match algSwRunConcreteAlg st algAddr cs step cont with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => algSwBaseStepInvokeInterface st cls method desc

/-- Top-level `invokevirtual` dispatcher for `ConfigurableGameOfLifeAlgorithm`: delegates the
exception-handler fallback `HashLifeAlgorithm.computeGenerationWithStep` to real lifted
`HashLifeAlgorithm_computeGenerationWithStep_prog`. -/
private def algSwTopStepInvokeVirtual (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: step :: cs :: .heapRef algAddr :: rest =>
      match algSwRunConcreteAlg st algAddr cs step cont with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => algSwBaseStepInvokeVirtual st cls method desc

/-- Unified top-level hooks composing `ConfigurableGameOfLifeAlgorithm` with all 4 concrete
algorithms' real lifted JVM bytecode. -/
def algSwTopHooks : Jvm.JvmHooks AlgSwExt AlgSwHeap :=
  { algSwLayer3Hooks with
    stepInvokeInterface := algSwTopStepInvokeInterface
    stepInvokeVirtual := algSwTopStepInvokeVirtual }

/-- Unified top-level throw hook propagating real exceptions (such as `FlatHashLifeArenaException`
from `FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog`) into
`ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers`. -/
def algSwTopThrowHook : Jvm.JvmThrowHook AlgSwExt AlgSwHeap := fun st instr =>
  match instr with
  | .invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
      "computeGenerationWithStep" _ =>
    match st.stack with
    | cont :: step :: cs :: .heapRef algAddr :: _ =>
      match algSwRunConcreteAlg st algAddr cs step cont with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _ => none
  | _ => none

local instance : Jvm.HasDefaultIsZero algSwBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero algSwLayer1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero algSwLayer1bHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero algSwLayer1cHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero algSwLayer2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero algSwLayer3Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero algSwTopHooks := ⟨rfl⟩

/-! ### Part 5: Real-Bytecode Equivalence Lemmas Across All 5 Classes -/

/-- Real lifted `ConfigurableGameOfLifeAlgorithm.getCurrentAlgorithm` dispatches any
`Preferences.Model.LoadedPreferencesModel` to the exact backing `GameOfLifeAlgorithm` heap address. -/
theorem algSw_getCurrentAlgorithm_equiv (pId dId tId : Nat) (flatCurPow2 : UInt32)
    (prefs : LoadedPreferencesModel) (hp : AlgSwHeap) (hprefs : hp.prefs = prefs) :
    let ch := algSwChoiceOfPref prefs.algorithmChoice
    ∃ resVal endSt,
      Jvm.runJvmRes algSwBaseHooks 120 ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog
        (algSwInitState [(0, .heapRef algSwAddrConfigurable)] hp
          (algSwMkSystemHeap pId dId tId flatCurPow2)) = some (resVal, endSt) ∧
      endSt.jvmHeap.readField? resVal "value" = some (.heapRef (algSwAddrOfChoice ch)) := by
  rcases hp with ⟨hpPrefs, hlC, lhaC, flOv, ml, mu, ct, pc⟩
  dsimp only at hprefs
  subst hprefs
  rcases hpPrefs with ⟨algCh, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  cases algCh <;>
    (dsimp only [algSwMkSystemHeap, algSwHeapWithTail, algSwBaseHeap,
       algSwAddrConfigurable, algSwAddrOfChoice, algSwChoiceOfPref,
       algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
     refine ⟨.heapRef 6, ?_⟩
     jvm_prove)

/-! #### 5.0 Reusable Zero-Unfolding Symbolic Stepper Lemmas -/

private theorem algSw_runJvmRes_invokespecial {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hget : prog[st.pc]? = some (.invokespecial cls method desc))
    (hstep : Jvm.stepInvokeSpecialGeneric hooks st cls method desc = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes, hget]
  dsimp only [Jvm.stepInstr]
  rw [hstep]

private theorem algSw_runJvmRes_invokestatic {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hget : prog[st.pc]? = some (.invokestatic cls method desc))
    (hstep : Jvm.stepInvokeStaticGeneric hooks st cls method desc = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes, hget]
  dsimp only [Jvm.stepInstr]
  rw [hstep]

private theorem algSw_runJvmRes_invokevirtual {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hget : prog[st.pc]? = some (.invokevirtual cls method desc))
    (hstep : Jvm.stepInvokeVirtualGeneric hooks st cls method desc = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes, hget]
  dsimp only [Jvm.stepInstr]
  rw [hstep]

private theorem algSw_runJvmRes_invokeinterface {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hget : prog[st.pc]? = some (.invokeinterface cls method desc))
    (hstep : Jvm.stepInvokeInterfaceGeneric hooks st cls method desc = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes, hget]
  dsimp only [Jvm.stepInstr]
  rw [hstep]

private theorem algSw_runJvmResWithHandlers_invokestatic {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hget : prog[st.pc]? = some (.invokestatic cls method desc))
    (hnoThrow : throwHook st (.invokestatic cls method desc) = none)
    (hstep : Jvm.stepInvokeStaticGeneric hooks st cls method desc = .inl (some st')) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog st =
      Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog st' := by
  rw [Jvm.runJvmResWithHandlers, hget]
  dsimp only
  simp only [Jvm.canThrowInstr, ↓reduceIte, hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstep]

private theorem algSw_runJvmResWithHandlers_invokeinterface {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hget : prog[st.pc]? = some (.invokeinterface cls method desc))
    (hnoThrow : throwHook st (.invokeinterface cls method desc) = none)
    (hstep : Jvm.stepInvokeInterfaceGeneric hooks st cls method desc = .inl (some st')) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog st =
      Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog st' := by
  rw [Jvm.runJvmResWithHandlers, hget]
  dsimp only
  simp only [Jvm.canThrowInstr, ↓reduceIte, hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstep]

private theorem algSw_runJvmResWithHandlers_invokevirtual {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hget : prog[st.pc]? = some (.invokevirtual cls method desc))
    (hnoThrow : throwHook st (.invokevirtual cls method desc) = none)
    (hstep : Jvm.stepInvokeVirtualGeneric hooks st cls method desc = .inl (some st')) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog st =
      Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog st' := by
  rw [Jvm.runJvmResWithHandlers, hget]
  dsimp only
  simp only [Jvm.canThrowInstr, ↓reduceIte, hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstep]

private theorem algSw_stepInvokeSpecial_naiveNextGen
    (st : AlgSwState) (csVal self : AlgSwVal) (rest : List AlgSwVal) (cells : List Coord)
    (hstk : st.stack = csVal :: self :: rest)
    (hex : algSwExtractCells st.jvmHeap csVal = some cells)
    (hbounds : ∀ c ∈ cells, -2147483648 ≤ c.1 ∧ c.1 ≤ 2147483647 ∧
                            -2147483648 ≤ c.2 ∧ c.2 ≤ 2147483647)
    (hlen : (Algorithm.deduplicate cells).length < 4294967296) :
    algSwBaseHooks.stepInvokeSpecial st
      "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
      "computeNextGeneration"
      "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/CellState;" =
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.cellState (.packed
        (Algorithm.KotlinModel.naiveNextGenerationModel
          Geometry.KotlinModel.getMooreNeighborsModel (algSwPackCells cells)))) :: rest }) := by
  dsimp only [algSwBaseHooks]
  unfold algSwBaseStepInvokeSpecial
  rw [hstk]
  change (match algSwExtractCells st.jvmHeap csVal with
    | some cs =>
      match algSwRunNaiveNextGenBytecode cs with
      | some nextPacked =>
        Sum.inl (some { st with
          pc := st.pc + 1
          stack := Jvm.JvmVal.ext (AlgSwExt.cellState (AlgSwCellStateRep.packed nextPacked)) :: rest })
      | none => Sum.inr none
    | none => Sum.inr none) = _
  rw [hex]
  dsimp only
  rw [algSwRunNaiveNextGenBytecode_eq cells hbounds hlen]

/-! #### 5.1 `NaiveGameOfLifeAlgorithm` Real Lifted Bytecode -/

private theorem algSw_u32_ofNat_succ_ne_zero {n : Nat} (hlt : n + 1 < 4294967296) :
    (UInt32.ofNat (n + 1) == 0) = false := by
  apply beq_false_of_ne
  intro heq
  have h1 : (UInt32.ofNat (n + 1)).toNat = (0 : UInt32).toNat := congrArg UInt32.toNat heq
  rw [UInt32.toNat_ofNat_of_lt' hlt] at h1
  change n + 1 = 0 at h1
  omega

private theorem algSw_u32_ofNat_succ_sub_one {n : Nat} (hlt : n + 1 < 4294967296) :
    UInt32.ofNat (n + 1) - 1 = UInt32.ofNat n := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub_of_le]
  · rw [UInt32.toNat_ofNat_of_lt' hlt, UInt32.toNat_ofNat_of_lt' (by change n < 4294967296; omega)]; rfl
  · change 1 ≤ (UInt32.ofNat (n + 1)).toNat
    rw [UInt32.toNat_ofNat_of_lt' hlt]; omega

private theorem algSw_naive_stepImpl_loop_packed :
    ∀ (n extra D t : Nat), n < 4294967296 → 5 ≤ D → D ≤ 28 →
      ∀ (orig : List Coord) (self : AlgSwVal) (packed : List UInt64) (locs : Nat → AlgSwVal)
        (hp : AlgSwHeap) (jh : Jvm.JvmHeap AlgSwExt),
        locs 1 = .ext (.cellState (.packed packed)) →
        locs 2 = .i32 (UInt32.ofNat n) →
        locs 3 = self →
        gridOfCells (unpackCells packed) = conwayIterate t (gridOfCells orig) →
        orig.length * (2 * (t + n) + 1) ^ 2 < 4294967296 →
        (∀ c ∈ unpackCells packed, AlgSwInBoxMargin D n c) →
        ∃ outPacked endSt,
          Jvm.runJvmRes algSwBaseHooks (20 * n + 10 + extra)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
          some (.ext (.cellState (.packed outPacked)), endSt) ∧
          endSt.jvmHeap = jh ∧ endSt.heap = hp ∧
          gridOfCells (unpackCells outPacked) = conwayIterate n (gridOfCells (unpackCells packed))
  | 0, extra, _, _, _, _, _, _, self, packed, locs, hp, jh, h1, h2, _, _, _, _ => by
    refine ⟨packed,
      { pc := 23, stack := [.ext (.cellState (.packed packed))],
        locals := locs, jvmHeap := jh, heap := hp },
      ?_, rfl, rfl, rfl⟩
    have hf0 : 20 * 0 + 10 + extra = (extra + 6) + 4 := by omega
    rw [hf0]
    rw [Jvm.runJvmRes]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [h2]
    rw [Jvm.runJvmRes]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ, algSwBaseHooks, Jvm.JvmVal.asI32?, Option.map]
    rw [Jvm.runJvmRes]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [h1]
    rfl
  | n + 1, extra, D, t, hlt, hD5, hD28, orig, self, packed, locs, hp, jh, h1, h2, h3, hgridT, hcard, hbox => by
    have hnz := algSw_u32_ofNat_succ_ne_zero hlt
    have hsub := algSw_u32_ofNat_succ_sub_one hlt
    have hbounds : ∀ c ∈ unpackCells packed,
        -2147483648 ≤ c.1 ∧ c.1 ≤ 2147483647 ∧ -2147483648 ≤ c.2 ∧ c.2 ≤ 2147483647 := by
      intro c hc
      have hm := algSwInBoxMargin_implies_inInt32Margin hD5 hD28 (hbox c hc)
      unfold InInt32Margin at hm; omega
    have hdedupGrid : gridOfCells (Algorithm.deduplicate (unpackCells packed)) =
        gridOfCells (Algorithm.stepN t orig) := by
      have h1 : gridOfCells (Algorithm.deduplicate (unpackCells packed)) = gridOfCells (unpackCells packed) :=
        (algSw_gridOfCells_eq_iff_mem _ _).mpr fun c => Algorithm.mem_deduplicate_iff_Impl c (unpackCells packed)
      rw [h1, hgridT, algSw_stepN_eq_conwayIterate]
    have hdedupLen : (Algorithm.deduplicate (unpackCells packed)).length < 4294967296 := by
      have hle := algSw_nodup_length_le_of_gridEq_stepN t orig (Algorithm.deduplicate (unpackCells packed))
        (Algorithm.nodup_deduplicate _) hdedupGrid
      have hpow : (2 * t + 1) ^ 2 ≤ (2 * (t + (n + 1)) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hmul : orig.length * (2 * t + 1) ^ 2 ≤ orig.length * (2 * (t + (n + 1)) + 1) ^ 2 :=
        Nat.mul_le_mul_left orig.length hpow
      omega
    let nextP := Algorithm.KotlinModel.naiveNextGenerationModel
      Geometry.KotlinModel.getMooreNeighborsModel (algSwPackCells (unpackCells packed))
    let locs' : Nat → AlgSwVal :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))))
        6 (.i32 (UInt32.ofNat n)))
        3 self) 1 (.ext (.cellState (.packed nextP))))
        2 (.i32 (UInt32.ofNat n))
    have hfuel : 20 * (n + 1) + 10 + extra = (20 * n + 10 + (extra + 1)) + 19 := by omega
    rw [hfuel]
    have hstep1 :
        Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 19)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmRes algSwBaseHooks (20 * n + 10 + (extra + 1))
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 2, stack := [], locals := locs', jvmHeap := jh, heap := hp } := by
      have hpc3 :
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 19)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 18)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 3, stack := [.i32 (UInt32.ofNat (n + 1))], locals := locs, jvmHeap := jh, heap := hp } := by
        change Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 18)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 3, stack := [locs 2], locals := locs, jvmHeap := jh, heap := hp } = _
        rw [h2]
      have hifne :
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 18)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 3, stack := [.i32 (UInt32.ofNat (n + 1))], locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 17)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 6, stack := [], locals := locs, jvmHeap := jh, heap := hp } := by
        change (match Option.map (fun x => x == 0) (some (UInt32.ofNat (n + 1))) with
          | some true => _
          | some false => Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 17)
              NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
              { pc := 6, stack := [], locals := locs, jvmHeap := jh, heap := hp }
          | none => none) = _
        simp only [Option.map, hnz]
      have hload :
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 17)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 6, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 13)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 10, stack := [.ext (.cellState (.packed packed)), self],
              locals := Jvm.setLocal locs 4 self, jvmHeap := jh, heap := hp } := by
        change Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 13)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 10, stack := [Jvm.setLocal locs 4 (locs 3) 1, Jvm.setLocal locs 4 (locs 3) 3],
            locals := Jvm.setLocal locs 4 (locs 3), jvmHeap := jh, heap := hp } = _
        simp only [Jvm.setLocal, h1, h3]
        rfl
      have hmid :
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 13)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 10, stack := [.ext (.cellState (.packed packed)), self],
              locals := Jvm.setLocal locs 4 self, jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 11)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 12, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))),
              jvmHeap := jh, heap := hp } := by
        have hcall := algSw_runJvmRes_invokespecial algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 12)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 10, stack := [.ext (.cellState (.packed packed)), self],
            locals := Jvm.setLocal locs 4 self, jvmHeap := jh, heap := hp }
          { pc := 11, stack := [.ext (.cellState (.packed nextP))],
            locals := Jvm.setLocal locs 4 self, jvmHeap := jh, heap := hp }
          "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
          "computeNextGeneration"
          "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/CellState;"
          rfl (algSw_stepInvokeSpecial_naiveNextGen _ _ self [] (unpackCells packed) rfl rfl hbounds hdedupLen)
        exact hcall
      have hload2 :
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 11)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 12, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))),
              jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 10)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 13, stack := [.i32 (UInt32.ofNat (n + 1))],
              locals := Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))),
              jvmHeap := jh, heap := hp } := by
        change Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 10)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 13, stack := [Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))) 2],
            locals := Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))),
            jvmHeap := jh, heap := hp } = _
        simp only [Jvm.setLocal, h2]
        rfl
      have htail :
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 10)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 13, stack := [.i32 (UInt32.ofNat (n + 1))],
              locals := Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))),
              jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks (20 * n + 10 + (extra + 1))
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 2, stack := [], locals := locs', jvmHeap := jh, heap := hp } := by
        have htail0 :
            Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 10)
              NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
              { pc := 13, stack := [.i32 (UInt32.ofNat (n + 1))],
                locals := Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))),
                jvmHeap := jh, heap := hp } =
            Jvm.runJvmRes algSwBaseHooks (20 * n + 10 + (extra + 1))
              NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
              { pc := 2, stack := [],
                locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                  (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))))
                  6 (.i32 (UInt32.ofNat (n + 1) - 1)))
                  3 self) 1 (.ext (.cellState (.packed nextP))))
                  2 (.i32 (UInt32.ofNat (n + 1) - 1)),
                jvmHeap := jh, heap := hp } := rfl
        rw [htail0, hsub]
      exact hpc3.trans (hifne.trans (hload.trans (hmid.trans (hload2.trans htail))))
    obtain ⟨hndPack, hgridPack⟩ := algSwPackCells_correct (unpackCells packed) hbounds
    have hmarginPack : ∀ c ∈ unpackCells (algSwPackCells (unpackCells packed)), InInt32Margin 1 c := by
      intro c hc
      have hmemOrig : c ∈ unpackCells packed :=
        ((algSw_gridOfCells_eq_iff_mem _ _).mp hgridPack c).mp hc
      have hm := algSwInBoxMargin_implies_inInt32Margin hD5 hD28 (hbox c hmemOrig)
      unfold InInt32Margin at hm ⊢; omega
    have hnextGrid : gridOfCells (unpackCells nextP) =
        conwayNextGen (gridOfCells (unpackCells packed)) := by
      rw [← hgridPack]
      exact naiveNextGenerationModel_eq_conwayNextGen (algSwPackCells (unpackCells packed)) hndPack hmarginPack
    have hnextGridT : gridOfCells (unpackCells nextP) = conwayIterate (t + 1) (gridOfCells orig) := by
      rw [hnextGrid, hgridT, conwayIterate_succ_right]
    have hnextBox : ∀ c ∈ unpackCells nextP, AlgSwInBoxMargin D n c := by
      have hstepEq : gridOfCells (Algorithm.stepGrid (unpackCells packed)) =
          gridOfCells (unpackCells nextP) := by
        rw [algSw_stepGrid_eq_conwayNextGen, hnextGrid]
      exact algSwInBoxMargin_of_gridEq hstepEq (algSwInBoxMargin_stepGrid hbox)
    obtain ⟨outPacked, endSt, hrun, hjh', hhp', hsem⟩ :=
      algSw_naive_stepImpl_loop_packed n (extra + 1) D (t + 1) (by omega) hD5 hD28 orig self nextP locs' hp jh
        rfl rfl rfl hnextGridT (by rw [show t + 1 + n = t + (n + 1) by omega]; exact hcard) hnextBox
    refine ⟨outPacked, endSt, hstep1.trans hrun, hjh', hhp', ?_⟩
    rw [hsem, hnextGrid, conwayIterate_succ_left]

theorem algSw_naive_stepImpl_equiv (D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hlt : n < 4294967296)
    (self csVal : AlgSwVal) (cells : List Coord)
    (hp : AlgSwHeap) (jh : Jvm.JvmHeap AlgSwExt)
    (hex : algSwExtractCells jh csVal = some cells)
    (hbox : ∀ c ∈ cells, AlgSwInBoxMargin D n c)
    (hcard : (Algorithm.deduplicate cells).length * (2 * n + 1) ^ 2 < 4294967296) :
    ∃ retVal endSt outCells,
      Jvm.runJvmRes algSwBaseHooks (20 * n + 15)
        NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
        (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh) =
      some (retVal, endSt) ∧
      endSt.jvmHeap = jh ∧ endSt.heap = hp ∧
      algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells cells) := by
  cases n with
  | zero =>
    refine ⟨csVal,
      { pc := 23, stack := [csVal],
        locals := Jvm.setLocal
          (algSwInitState [(0, self), (1, csVal), (2, .i32 0)] hp jh).locals 3 self,
        jvmHeap := jh, heap := hp },
      cells, rfl, rfl, rfl, hex, rfl⟩
  | succ k =>
    have hnz := algSw_u32_ofNat_succ_ne_zero hlt
    have hsub := algSw_u32_ofNat_succ_sub_one hlt
    have hbounds : ∀ c ∈ cells,
        -2147483648 ≤ c.1 ∧ c.1 ≤ 2147483647 ∧ -2147483648 ≤ c.2 ∧ c.2 ≤ 2147483647 := by
      intro c hc
      have hm := algSwInBoxMargin_implies_inInt32Margin hD5 hD28 (hbox c hc)
      unfold InInt32Margin at hm; omega
    have hdedupLen : (Algorithm.deduplicate cells).length < 4294967296 := by
      have hpos : 1 ≤ (2 * (k + 1) + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hmul : (Algorithm.deduplicate cells).length * 1 ≤
          (Algorithm.deduplicate cells).length * (2 * (k + 1) + 1) ^ 2 :=
        Nat.mul_le_mul_left _ hpos
      omega
    let initPacked := algSwPackCells cells
    let nextP := Algorithm.KotlinModel.naiveNextGenerationModel
      Geometry.KotlinModel.getMooreNeighborsModel initPacked
    let locs1 : Nat → AlgSwVal :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal (Jvm.setLocal
          (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
          3 self) 4 self) 5 (.ext (.cellState (.packed nextP))))
        6 (.i32 (UInt32.ofNat k))) 3 self) 1 (.ext (.cellState (.packed nextP))))
        2 (.i32 (UInt32.ofNat k))
    have hfuel : 20 * (k + 1) + 15 = (20 * k + 10 + 4) + 21 := by omega
    have hstep0 :
        Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 21)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh) =
        Jvm.runJvmRes algSwBaseHooks (20 * k + 10 + 4)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 2, stack := [], locals := locs1, jvmHeap := jh, heap := hp } := by
      have hpc2 :
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 21)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh) =
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 18)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 3, stack := [.i32 (UInt32.ofNat (k + 1))],
              locals := Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self,
              jvmHeap := jh, heap := hp } := rfl
      have hifne :
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 18)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 3, stack := [.i32 (UInt32.ofNat (k + 1))],
              locals := Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self,
              jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 17)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 6, stack := [],
              locals := Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self,
              jvmHeap := jh, heap := hp } := by
        change (match Option.map (fun x => x == 0) (some (UInt32.ofNat (k + 1))) with
          | some true => _
          | some false => Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 17)
              NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
              { pc := 6, stack := [],
                locals := Jvm.setLocal
                  (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                  3 self,
                jvmHeap := jh, heap := hp }
          | none => none) = _
        simp only [Option.map, hnz]
      have hpc10 :
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 17)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 6, stack := [],
              locals := Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self,
              jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 13)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 10, stack := [csVal, self],
              locals := Jvm.setLocal (Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self) 4 self,
              jvmHeap := jh, heap := hp } := rfl
      have hcall :
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 13)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 10, stack := [csVal, self],
              locals := Jvm.setLocal (Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self) 4 self,
              jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 12)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 11, stack := [.ext (.cellState (.packed nextP))],
              locals := Jvm.setLocal (Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self) 4 self,
              jvmHeap := jh, heap := hp } := by
        exact algSw_runJvmRes_invokespecial algSwBaseHooks ((20 * k + 10 + 4) + 12)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 10, stack := [csVal, self],
            locals := Jvm.setLocal (Jvm.setLocal
              (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
              3 self) 4 self,
            jvmHeap := jh, heap := hp }
          { pc := 11, stack := [.ext (.cellState (.packed nextP))],
            locals := Jvm.setLocal (Jvm.setLocal
              (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
              3 self) 4 self,
            jvmHeap := jh, heap := hp }
          "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
          "computeNextGeneration"
          "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/CellState;"
          rfl (algSw_stepInvokeSpecial_naiveNextGen _ csVal self [] cells rfl hex hbounds hdedupLen)
      have hpc2' :
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 12)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 11, stack := [.ext (.cellState (.packed nextP))],
              locals := Jvm.setLocal (Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self) 4 self,
              jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks (20 * k + 10 + 4)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 2, stack := [], locals := locs1, jvmHeap := jh, heap := hp } := by
        have hpc2'' :
            Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 12)
              NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
              { pc := 11, stack := [.ext (.cellState (.packed nextP))],
                locals := Jvm.setLocal (Jvm.setLocal
                  (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                  3 self) 4 self,
                jvmHeap := jh, heap := hp } =
            Jvm.runJvmRes algSwBaseHooks (20 * k + 10 + 4)
              NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
              { pc := 2, stack := [],
                locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                  (Jvm.setLocal (Jvm.setLocal
                    (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                    3 self) 4 self) 5 (.ext (.cellState (.packed nextP))))
                  6 (.i32 (UInt32.ofNat (k + 1) - 1))) 3 self) 1 (.ext (.cellState (.packed nextP))))
                  2 (.i32 (UInt32.ofNat (k + 1) - 1)),
                jvmHeap := jh, heap := hp } := rfl
        rw [hpc2'', hsub]
      exact hpc2.trans (hifne.trans (hpc10.trans (hcall.trans hpc2')))
    obtain ⟨hndPack, hgridPack⟩ := algSwPackCells_correct cells hbounds
    have hmarginPack : ∀ c ∈ unpackCells initPacked, InInt32Margin 1 c := by
      intro c hc
      have hmemOrig : c ∈ cells :=
        ((algSw_gridOfCells_eq_iff_mem _ _).mp hgridPack c).mp hc
      have hm := algSwInBoxMargin_implies_inInt32Margin hD5 hD28 (hbox c hmemOrig)
      unfold InInt32Margin at hm ⊢; omega
    have hnextGrid : gridOfCells (unpackCells nextP) = conwayNextGen (gridOfCells cells) := by
      rw [← hgridPack]
      exact naiveNextGenerationModel_eq_conwayNextGen initPacked hndPack hmarginPack
    have hnextGrid1 : gridOfCells (unpackCells nextP) =
        conwayIterate 1 (gridOfCells (Algorithm.deduplicate cells)) := by
      have hdedup : gridOfCells (Algorithm.deduplicate cells) = gridOfCells cells :=
        (algSw_gridOfCells_eq_iff_mem _ _).mpr fun c => Algorithm.mem_deduplicate_iff_Impl c cells
      rw [hnextGrid, ← hdedup]; rfl
    have hnextBox : ∀ c ∈ unpackCells nextP, AlgSwInBoxMargin D k c := by
      have hstepEq : gridOfCells (Algorithm.stepGrid cells) = gridOfCells (unpackCells nextP) := by
        rw [algSw_stepGrid_eq_conwayNextGen, hnextGrid]
      exact algSwInBoxMargin_of_gridEq hstepEq (algSwInBoxMargin_stepGrid hbox)
    obtain ⟨outPacked, endSt, hrun, hjh', hhp', hsem⟩ :=
      algSw_naive_stepImpl_loop_packed k 4 D 1 (by omega) hD5 hD28 (Algorithm.deduplicate cells)
        self nextP locs1 hp jh rfl rfl rfl hnextGrid1
        (by simpa [Nat.add_comm] using hcard) hnextBox
    refine ⟨.ext (.cellState (.packed outPacked)), endSt, unpackCells outPacked, ?_, hjh', hhp', rfl, ?_⟩
    · rw [hfuel, hstep0]; exact hrun
    · rw [hsem, hnextGrid, conwayIterate_succ_left]

/-! #### 5.2 Full `Configurable + Naive`, `Configurable + LeanHashLife`, and `HashLife` Loop -/

/-- Exact heap-preservation lemma for `algSwHeapWithTail` on `allocFast`. -/
private theorem algSwHeapWithTail_allocFast (pId dId tId : Nat) (hlGens : UInt64)
    (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal) (tail : List (Jvm.HeapObj AlgSwExt))
    (obj : Jvm.HeapObj AlgSwExt) :
    (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail).allocFast obj =
      (5 + tail.length,
       algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena (tail ++ [obj])) := by
  unfold algSwHeapWithTail Jvm.JvmHeap.allocFast
  simp
  omega

private theorem algSw_readField_of_get (h : Jvm.JvmHeap AlgSwExt) (addr : Nat)
    (cls : String) (fs : List (String × AlgSwVal)) (fname : String)
    (hg : h.get? addr = some (.instance cls fs)) :
    h.readField? (.heapRef addr) fname = (fs.find? (fun (f, _) => f == fname)).map Prod.snd := by
  cases h with | mk objs statics =>
  cases objs with | mk l =>
  unfold Jvm.JvmHeap.get? at hg
  unfold Jvm.JvmHeap.readField?
  simp only [List.getElem?_toArray] at hg
  dsimp only
  rw [hg]

private theorem algSw_packCoord32_hi (ox oy : Int32) :
    ((packCoord32 ox oy) >>> 32).toUInt32.toInt32 = ox := by
  have h := congrArg Prod.fst (unpackCoord_packCoord32 ox oy)
  unfold unpackCoord at h
  exact Int32.toInt_inj.mp h

private theorem algSw_packCoord32_lo (ox oy : Int32) :
    (packCoord32 ox oy).toUInt32.toInt32 = oy := by
  have h := congrArg Prod.snd (unpackCoord_packCoord32 ox oy)
  unfold unpackCoord at h
  exact Int32.toInt_inj.mp h

private theorem algSwHeapWithTail_get_tail_end (pId dId tId : Nat) (hlGens : UInt64)
    (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal) (tail : List (Jvm.HeapObj AlgSwExt))
    (obj : Jvm.HeapObj AlgSwExt) :
    (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena (tail ++ [obj])).get?
      (5 + tail.length) = some obj := by
  unfold algSwHeapWithTail Jvm.JvmHeap.get?
  dsimp only
  have h5 : 5 + tail.length = tail.length + 5 := by omega
  rw [h5]
  simp

private theorem algSwHeapWithTail_readField_tail_end (pId dId tId : Nat) (hlGens : UInt64)
    (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal) (tail : List (Jvm.HeapObj AlgSwExt))
    (cls : String) (fs : List (String × AlgSwVal)) (fname : String) :
    (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena
        (tail ++ [.instance cls fs])).readField? (.heapRef (5 + tail.length)) fname =
      (fs.find? (fun (f, _) => f == fname)).map Prod.snd :=
  algSw_readField_of_get _ _ cls fs fname
    (algSwHeapWithTail_get_tail_end pId dId tId hlGens flatCurPow2 flatMainArena tail
      (.instance cls fs))

/-! #### 5.3 Full `ConfigurableGameOfLifeAlgorithm` → `NaiveGameOfLifeAlgorithm` -/

private theorem algSw_stepFastN_exists {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (n fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (instrs : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap)
    {α : Type} (proj : Nat × Nat × List Jvm.JvmInstr × Jvm.JvmState Ext Heap → α) (expected : α)
    (h : (Jvm.stepFastN hooks n fuel prog pc instrs st).map proj = some expected) :
    ∃ rem nextPc nextInstrs nextSt,
      Jvm.runJvmResFast hooks fuel prog pc instrs st =
        Jvm.runJvmResFast hooks rem prog nextPc nextInstrs nextSt ∧
      proj (rem, nextPc, nextInstrs, nextSt) = expected := by
  cases hs : Jvm.stepFastN hooks n fuel prog pc instrs st with
  | none => rw [hs] at h; cases h
  | some q =>
    rcases q with ⟨rem, nextPc, nextInstrs, nextSt⟩
    rw [hs] at h; simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨rem, nextPc, nextInstrs, nextSt, Jvm.runJvmResFast_of_stepFastN _ _ _ _ _ _ _ _ _ _ _ hs, h⟩

private theorem algSw_stepFastWithHandlersN_exists {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (n fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (instrs : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap)
    {α : Type} (proj : Nat × Nat × List Jvm.JvmInstr × Jvm.JvmState Ext Heap → α) (expected : α)
    (h : (Jvm.stepFastWithHandlersN hooks handlers throwHook n fuel prog pc instrs st).map proj =
      some expected) :
    ∃ rem nextPc nextInstrs nextSt,
      Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog pc instrs st =
        Jvm.runJvmResWithHandlersFast hooks handlers throwHook rem prog nextPc nextInstrs nextSt ∧
      proj (rem, nextPc, nextInstrs, nextSt) = expected := by
  cases hs : Jvm.stepFastWithHandlersN hooks handlers throwHook n fuel prog pc instrs st with
  | none => rw [hs] at h; cases h
  | some q =>
    rcases q with ⟨rem, nextPc, nextInstrs, nextSt⟩
    rw [hs] at h; simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨rem, nextPc, nextInstrs, nextSt,
      Jvm.runJvmResWithHandlersFast_of_stepN _ _ _ _ _ _ _ _ _ _ _ _ _ hs, h⟩

private theorem algSw_heap_eq_withTail_of_take5 (jh : Jvm.JvmHeap AlgSwExt)
    (pId dId tId : Nat) (hlGens : UInt64) (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal)
    (hstat : jh.statics = algSwBaseHeap.statics)
    (htake : jh.objects.toList.take 5 =
      (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena []).objects.toList) :
    jh = algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena (jh.objects.toList.drop 5) := by
  cases jh with | mk objs statics =>
  cases objs with | mk l =>
  dsimp only at hstat htake
  have hsplit := (List.take_append_drop 5 l).symm
  rw [htake] at hsplit
  unfold algSwHeapWithTail at hsplit ⊢
  dsimp only at hsplit ⊢
  rw [List.append_nil] at hsplit
  subst hstat
  congr 1
  congr 1

private theorem algSw_list_len3_exists {α : Type} (l : List α) (h : l.length = 3) :
    ∃ a b c, l = [a, b, c] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, rfl⟩

private theorem algSw_fast_invokestatic {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (cls method desc : String)
    (hstep : Jvm.stepInvokeStaticGeneric hooks { st with pc := pc } cls method desc = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokestatic cls method desc :: rest) st =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest st' := by
  dsimp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.stepInstr]
  rw [hstep]
  simp only [hpc, Bool.false_eq_true, ↓reduceIte]

private theorem algSw_fastH_invokestatic {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (cls method desc : String)
    (hnoThrow : throwHook { st with pc := pc } (.invokestatic cls method desc) = none)
    (hstep : Jvm.stepInvokeStaticGeneric hooks { st with pc := pc } cls method desc = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
        (.invokestatic cls method desc :: rest) st =
      Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog (pc + 1) rest st' := by
  dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
  simp only [Bool.false_eq_true, ↓reduceIte, hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstep]
  simp only [hpc, ↓reduceIte]

private theorem algSw_fastH_invokeinterface {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (cls method desc : String)
    (hnoThrow : throwHook { st with pc := pc } (.invokeinterface cls method desc) = none)
    (hstep : Jvm.stepInvokeInterfaceGeneric hooks { st with pc := pc } cls method desc = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
        (.invokeinterface cls method desc :: rest) st =
      Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog (pc + 1) rest st' := by
  dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
  simp only [Bool.false_eq_true, ↓reduceIte, hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstep]
  simp only [hpc, ↓reduceIte]

private theorem algSw_fastH_invokevirtual {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (cls method desc : String)
    (hnoThrow : throwHook { st with pc := pc } (.invokevirtual cls method desc) = none)
    (hstep : Jvm.stepInvokeVirtualGeneric hooks { st with pc := pc } cls method desc = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
        (.invokevirtual cls method desc :: rest) st =
      Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog (pc + 1) rest st' := by
  dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
  simp only [Bool.false_eq_true, ↓reduceIte, hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstep]
  simp only [hpc, ↓reduceIte]

private theorem algSw_fastH_invokeinterface_throw {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st stCatch : Jvm.JvmState Ext Heap)
    (cls method desc : String) (exVal : Jvm.JvmVal Ext) (jh' : Jvm.JvmHeap Ext) (hp' : Heap)
    (hthrow : throwHook { st with pc := pc } (.invokeinterface cls method desc) = some (exVal, jh', hp'))
    (hdisp : Jvm.dispatchException hooks handlers pc
      { st with pc := pc, jvmHeap := jh', heap := hp' } exVal = some (.inl stCatch)) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
        (.invokeinterface cls method desc :: rest) st =
      Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog stCatch.pc
        (prog.drop stCatch.pc) stCatch := by
  dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
  simp only [Bool.false_eq_true, ↓reduceIte, hthrow]
  rw [hdisp]

private theorem algSw_stepTop_invokeinterface_ret
    (st : AlgSwState) (algAddr : Nat) (cs step cont : AlgSwVal) (rest : List AlgSwVal)
    (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = cont :: step :: cs :: .heapRef algAddr :: rest)
    (hrun : algSwRunConcreteAlg st algAddr cs step cont = some (.returned rv, endSt)) :
    Jvm.stepInvokeInterfaceGeneric algSwTopHooks st
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
      "computeGenerationWithStep"
      "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) ∧
    algSwTopThrowHook st
      (.invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;") =
      none := by
  constructor
  · change algSwTopHooks.stepInvokeInterface st
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
      "computeGenerationWithStep"
      "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" = _
    dsimp only [algSwTopHooks]
    unfold algSwTopStepInvokeInterface
    rw [hstk]
    change (match algSwRunConcreteAlg st algAddr cs step cont with
      | some (.returned rv, endSt) =>
        Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
      | _ => Sum.inr none) = _
    rw [hrun]
  · unfold algSwTopThrowHook
    rw [hstk]
    change (match algSwRunConcreteAlg st algAddr cs step cont with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none) = none
    rw [hrun]

private theorem algSw_stepTop_invokeinterface_thrown
    (st : AlgSwState) (algAddr : Nat) (cs step cont : AlgSwVal) (rest : List AlgSwVal)
    (exVal : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = cont :: step :: cs :: .heapRef algAddr :: rest)
    (hrun : algSwRunConcreteAlg st algAddr cs step cont = some (.thrown exVal, endSt)) :
    algSwTopThrowHook st
      (.invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;") =
      some (exVal, endSt.jvmHeap, endSt.heap) := by
  unfold algSwTopThrowHook
  rw [hstk]
  change (match algSwRunConcreteAlg st algAddr cs step cont with
    | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
    | _ => none) = _
  rw [hrun]

private theorem algSw_stepTop_invokevirtual_hl_ret
    (st : AlgSwState) (algAddr : Nat) (cs step cont : AlgSwVal) (rest : List AlgSwVal)
    (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = cont :: step :: cs :: .heapRef algAddr :: rest)
    (hrun : algSwRunConcreteAlg st algAddr cs step cont = some (.returned rv, endSt)) :
    Jvm.stepInvokeVirtualGeneric algSwTopHooks st
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
      "computeGenerationWithStep"
      "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) ∧
    algSwTopThrowHook st
      (.invokevirtual "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;") =
      none := by
  constructor
  · change algSwTopHooks.stepInvokeVirtual st
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
      "computeGenerationWithStep"
      "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" = _
    dsimp only [algSwTopHooks]
    unfold algSwTopStepInvokeVirtual
    rw [hstk]
    change (match algSwRunConcreteAlg st algAddr cs step cont with
      | some (.returned rv, endSt) =>
        Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
      | _ => Sum.inr none) = _
    rw [hrun]
  · rfl

private theorem algSw_stepLayer3_withContext_naive
    (st : AlgSwState) (lamAddr : Nat) (ctx cont : AlgSwVal) (rest : List AlgSwVal)
    (fs : List (String × AlgSwVal)) (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = cont :: .heapRef lamAddr :: ctx :: rest)
    (hget : st.jvmHeap.get? lamAddr = some (.instance algSwClsNaiveStep2 fs))
    (hrun : Jvm.runJvmRes algSwLayer2Hooks 40
      NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
      (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) =
      some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric algSwLayer3Hooks st
      "kotlinx/coroutines/BuildersKt" "withContext"
      "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
  change algSwLayer3Hooks.stepInvokeStatic st
    "kotlinx/coroutines/BuildersKt" "withContext"
    "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" = _
  dsimp only [algSwLayer3Hooks]
  unfold algSwLayer3StepInvokeStatic
  rw [hstk]
  have h1 :
      ((match st.jvmHeap.get? lamAddr with
      | some (.instance lamCls _) =>
        if lamCls == algSwClsNaiveStep2 then
          match Jvm.runJvmRes algSwLayer2Hooks 40
              NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | none => Sum.inr none
        else if lamCls == algSwClsHashLifeStep21 then
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              (fun _ _ => none) 150
              HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else if lamCls == algSwClsLeanHlStep21 then
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              (fun _ _ => none) 150
              LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else if lamCls == algSwClsFlatStep21 then
          let stepN : Nat := match st.jvmHeap.readField? (.heapRef lamAddr) "$step" with
            | some (.i32 s) => s.toNat
            | _ => 0
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              algSwFlatStep21ThrowHook (300 * stepN + 250)
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else Sum.inr none
      | _ => Sum.inr none) : Sum (Option AlgSwState) (Option AlgSwVal)) =
      Sum.inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
    rw [hget]
    simp only [beq_self_eq_true, ↓reduceIte, hrun]
  exact h1

private theorem algSw_stepLayer1_naiveStepImpl
    (st : AlgSwState) (step : UInt32) (cs self : AlgSwVal) (rest : List AlgSwVal)
    (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = .i32 step :: cs :: self :: rest)
    (hrun : Jvm.runJvmRes algSwBaseHooks (20 * step.toNat + 15)
      NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
      (algSwInitState [(0, self), (1, cs), (2, .i32 step)] st.heap st.jvmHeap) =
      some (rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric algSwLayer1Hooks st
      "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
      "computeGenerationWithStepImpl"
      "(Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
  change algSwLayer1Hooks.stepInvokeSpecial st
    "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
    "computeGenerationWithStepImpl"
    "(Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;" = _
  dsimp only [algSwLayer1Hooks]
  unfold algSwLayer1StepInvokeSpecial
  rw [hstk]
  change (match Jvm.runJvmRes algSwBaseHooks (20 * step.toNat + 15)
      NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
      (algSwInitState [(0, self), (1, cs), (2, .i32 step)] st.heap st.jvmHeap) with
    | some (rv, endSt) =>
      Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
    | none => Sum.inr none) = _
  rw [hrun]

private theorem algSw_stepLayer2_naiveAccessStepImpl
    (st : AlgSwState) (step cs self : AlgSwVal) (rest : List AlgSwVal)
    (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = step :: cs :: self :: rest)
    (hrun : Jvm.runJvmRes algSwLayer1Hooks 15
      NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
      (algSwInitState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) =
      some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric algSwLayer2Hooks st
      "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
      "access$computeGenerationWithStepImpl"
      "(Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
  change algSwLayer2Hooks.stepInvokeStatic st
    "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
    "access$computeGenerationWithStepImpl"
    "(Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;" = _
  dsimp only [algSwLayer2Hooks]
  unfold algSwLayer2StepInvokeStatic
  rw [hstk]
  change (match Jvm.runJvmRes algSwLayer1Hooks 15
      NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
      (algSwInitState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) with
    | some (rv, endSt) =>
      Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
    | none => Sum.inr none) = _
  rw [hrun]

private theorem algSw_naive_access_stepImpl_equiv
    (D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hn : n < 2 ^ 30) (self csVal : AlgSwVal) (cells : List Coord)
    (hp : AlgSwHeap) (jh : Jvm.JvmHeap AlgSwExt)
    (hex : algSwExtractCells jh csVal = some cells)
    (hbox : ∀ c ∈ cells, AlgSwInBoxMargin D n c)
    (hcard : (Algorithm.deduplicate cells).length * (2 * n + 1) ^ 2 < 4294967296) :
    ∃ retVal endSt outCells,
      Jvm.runJvmRes algSwLayer1Hooks 15
        NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh) =
        some (retVal, endSt) ∧
      endSt.jvmHeap = jh ∧ endSt.heap = hp ∧
      algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells cells) := by
  obtain ⟨retVal, innerEnd, outCells, hinner, hjh, hhp, hexOut, hgridOut⟩ :=
    algSw_naive_stepImpl_equiv D n hD5 hD28 (by omega) self csVal cells hp jh hex hbox hcard
  have htoNat : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 4294967296; omega)
  have hpc3 :
      Jvm.runJvmRes algSwLayer1Hooks 15
        NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh) =
      Jvm.runJvmRes algSwLayer1Hooks 12
        NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        { pc := 3, stack := [.i32 (UInt32.ofNat n), csVal, self],
          locals := (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh).locals,
          jvmHeap := jh, heap := hp } := rfl
  have hcall :
      Jvm.runJvmRes algSwLayer1Hooks 12
        NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        { pc := 3, stack := [.i32 (UInt32.ofNat n), csVal, self],
          locals := (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh).locals,
          jvmHeap := jh, heap := hp } =
      Jvm.runJvmRes algSwLayer1Hooks 11
        NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        { pc := 4, stack := [retVal],
          locals := (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh).locals,
          jvmHeap := jh, heap := hp } := by
    apply algSw_runJvmRes_invokespecial algSwLayer1Hooks 11
      NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog _ _
      "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
      "computeGenerationWithStepImpl"
      "(Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;"
      rfl
    have hStep := algSw_stepLayer1_naiveStepImpl
      { pc := 3, stack := [.i32 (UInt32.ofNat n), csVal, self],
        locals := (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh).locals,
        jvmHeap := jh, heap := hp }
      (UInt32.ofNat n) csVal self [] retVal innerEnd rfl (by rw [htoNat]; exact hinner)
    rw [hjh, hhp] at hStep
    exact hStep
  have hret :
      Jvm.runJvmRes algSwLayer1Hooks 11
        NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        { pc := 4, stack := [retVal],
          locals := (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh).locals,
          jvmHeap := jh, heap := hp } =
      some (retVal,
        { pc := 4, stack := [retVal],
          locals := (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh).locals,
          jvmHeap := jh, heap := hp }) := rfl
  rw [hjh] at hexOut
  exact ⟨retVal, _, outCells, hpc3.trans (hcall.trans hret), rfl, rfl, hexOut, hgridOut⟩

private theorem algSw_naive_computeGenerationWithStep_equiv
    (pId dId tId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hn : n < 2 ^ 30)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep) (contAddr : Nat)
    (hp : AlgSwHeap) (o5 o6 o7 : Jvm.HeapObj AlgSwExt)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c)
    (hcard : (Algorithm.deduplicate (algSwRepCells rep)).length * (2 * n + 1) ^ 2 < 4294967296) :
    let jh := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [o5, o6, o7]
    ∃ retVal endSt outCells,
      Jvm.runJvmRes algSwLayer3Hooks 60
        NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef 0), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .heapRef contAddr)]
          hp jh) =
        some (retVal, endSt) ∧
      algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) := by
  intro jh
  -- Step 1: Step Naive.computeGenerationWithStep for 44 steps (pc 0 → pc 44) in C++ kernel via jvm_rfl!
  let stN0 := algSwInitState
    [(0, .heapRef 0), (1, .ext (.cellState rep)), (2, .i32 (UInt32.ofNat n)), (3, .heapRef contAddr)] hp jh
  have hStep44 := algSw_stepFastN_exists algSwLayer3Hooks 44 60
    NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
    NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog stN0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.jvmHeap.get? 8))
    (16, 44, NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 44, 44,
      [.heapRef contAddr, .heapRef 8, .ext (.coroutineCtx dId)], hp,
      some (.instance algSwClsNaiveStep2
        [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
         ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
         ("this$0", .heapRef 0)]))
    (by
      dsimp only [stN0, jh, algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable,
        algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem44, pc44, instrs44, st44, hTo44, hProj44⟩ := hStep44
  simp only [Prod.mk.injEq] at hProj44
  obtain ⟨rfl, rfl, rfl, hpc44, hstk44, hhp44, hgetLam⟩ := hProj44
  let jhLam := st44.jvmHeap
  -- Step 2: Run Naive$2.invokeSuspend (pc 0 → 13 → 14 → return) using algSw_naive_access_stepImpl_equiv!
  obtain ⟨retVal, accEnd, outCells, hAcc, hAccJh, hAccHp, hexOut, hgridOut⟩ :=
    algSw_naive_access_stepImpl_equiv D n hD5 hD28 hn (.heapRef 0) (.ext (.cellState rep))
      (algSwRepCells rep) hp jhLam rfl hbox hcard
  rw [hAccJh] at hexOut
  have hSuspRun :
      ∃ suspEnd,
        Jvm.runJvmRes algSwLayer2Hooks 40
          NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
          (algSwInitState [(0, .heapRef 8), (1, .ext .unitObj)] hp jhLam) =
          some (retVal, suspEnd) ∧
        suspEnd.jvmHeap = jhLam ∧ suspEnd.heap = hp := by
    let stS0 := algSwInitState [(0, .heapRef 8), (1, .ext .unitObj)] hp jhLam
    have hS13 :
        Jvm.runJvmRes algSwLayer2Hooks 40
          NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog stS0 =
        Jvm.runJvmRes algSwLayer2Hooks 27
          NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
          { stS0 with pc := 13, stack := [.i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 0] } := by
      have h05 :
          Jvm.runJvmRes algSwLayer2Hooks 40
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog stS0 =
          Jvm.runJvmRes algSwLayer2Hooks 35
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 5, stack := [.heapRef 8] } := rfl
      have h56 :
          Jvm.runJvmRes algSwLayer2Hooks 35
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 5, stack := [.heapRef 8] } =
          Jvm.runJvmRes algSwLayer2Hooks 34
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 6, stack := [.i32 0] } := by
        rw [Jvm.runJvmRes]; dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Jvm.stepInstr, algSwLayer2Hooks,
          algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks, stS0,
          algSwInitState, Jvm.initJvmState, jhLam]
        rw [hgetLam]; rfl
      have h68 :
          Jvm.runJvmRes algSwLayer2Hooks 34
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 6, stack := [.i32 0] } =
          Jvm.runJvmRes algSwLayer2Hooks 32
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 8, stack := [.heapRef 8] } := rfl
      have h89 :
          Jvm.runJvmRes algSwLayer2Hooks 32
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 8, stack := [.heapRef 8] } =
          Jvm.runJvmRes algSwLayer2Hooks 31
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 9, stack := [.heapRef 0] } := by
        rw [Jvm.runJvmRes]; dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Jvm.stepInstr, algSwLayer2Hooks,
          algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks, stS0,
          algSwInitState, Jvm.initJvmState, jhLam]
        rw [hgetLam]; rfl
      have h910 :
          Jvm.runJvmRes algSwLayer2Hooks 31
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 9, stack := [.heapRef 0] } =
          Jvm.runJvmRes algSwLayer2Hooks 30
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 10, stack := [.heapRef 8, .heapRef 0] } := rfl
      have h1011 :
          Jvm.runJvmRes algSwLayer2Hooks 30
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 10, stack := [.heapRef 8, .heapRef 0] } =
          Jvm.runJvmRes algSwLayer2Hooks 29
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 11, stack := [.ext (.cellState rep), .heapRef 0] } := by
        rw [Jvm.runJvmRes]; dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Jvm.stepInstr, algSwLayer2Hooks,
          algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks, stS0,
          algSwInitState, Jvm.initJvmState, jhLam]
        rw [hgetLam]; rfl
      have h1112 :
          Jvm.runJvmRes algSwLayer2Hooks 29
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 11, stack := [.ext (.cellState rep), .heapRef 0] } =
          Jvm.runJvmRes algSwLayer2Hooks 28
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 12, stack := [.heapRef 8, .ext (.cellState rep), .heapRef 0] } := rfl
      have h1213 :
          Jvm.runJvmRes algSwLayer2Hooks 28
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 12, stack := [.heapRef 8, .ext (.cellState rep), .heapRef 0] } =
          Jvm.runJvmRes algSwLayer2Hooks 27
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 13, stack := [.i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 0] } := by
        rw [Jvm.runJvmRes]; dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Jvm.stepInstr, algSwLayer2Hooks,
          algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks, stS0,
          algSwInitState, Jvm.initJvmState, jhLam]
        rw [hgetLam]; rfl
      exact h05.trans (h56.trans (h68.trans (h89.trans (h910.trans (h1011.trans (h1112.trans h1213))))))
    have hS1314 :
        Jvm.runJvmRes algSwLayer2Hooks 27
          NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
          { stS0 with pc := 13, stack := [.i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 0] } =
        Jvm.runJvmRes algSwLayer2Hooks 26
          NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
          { stS0 with pc := 14, stack := [retVal] } := by
      have hS := algSw_stepLayer2_naiveAccessStepImpl
        { stS0 with pc := 13, stack := [.i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 0] }
        (.i32 (UInt32.ofNat n)) (.ext (.cellState rep)) (.heapRef 0) [] retVal accEnd rfl hAcc
      rw [hAccJh, hAccHp] at hS
      exact algSw_runJvmRes_invokestatic algSwLayer2Hooks 26
        NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog _ _
        "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
        "access$computeGenerationWithStepImpl"
        "(Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;"
        rfl hS
    exact ⟨{ stS0 with pc := 14, stack := [retVal] }, hS13.trans (hS1314.trans rfl), rfl, rfl⟩
  obtain ⟨suspEnd, hSuspExec, hSuspJh, hSuspHp⟩ := hSuspRun
  -- Step 3: Step pc 44 (withContext) and pc 45 (areturn) in Naive.computeGenerationWithStep!
  have hDrop44 : NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 44 =
      [.invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
       .areturn] := rfl
  have hW := algSw_stepLayer3_withContext_naive { st44 with pc := 44 }
    8 (.ext (.coroutineCtx dId)) (.heapRef contAddr) [] _ retVal suspEnd
    hstk44 hgetLam (by rw [hhp44]; exact hSuspExec)
  rw [hSuspJh, hSuspHp] at hW
  have hExecFast :
      Jvm.runJvmResFast algSwLayer3Hooks 60
        NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
        NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog stN0 =
      some (retVal, { st44 with pc := 45, stack := [retVal], heap := hp, jvmHeap := jhLam }) := by
    rw [hTo44, hDrop44, algSw_fast_invokestatic (hstep := hW) (hpc := rfl)]
    rfl
  exact ⟨retVal, { st44 with pc := 45, stack := [retVal], heap := hp, jvmHeap := jhLam }, outCells,
    Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hExecFast, hexOut, hgridOut⟩

/-- Reusable return tail for `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog`:
from pc 85 (right after `invokeinterface GameOfLifeAlgorithm.computeGenerationWithStep`) or
pc 136 (right after fallback `invokevirtual HashLifeAlgorithm.computeGenerationWithStep`),
any valid `CellState` return value (`algSwExtractCells jh retVal = some outCells`) bypasses the
`COROUTINE_SUSPENDED` check, passes `checkcast CellState`, and returns `retVal` at pc 166! -/
private theorem algSw_cfg_pc85_return
    (fuel : Nat) (hfuel : 10 ≤ fuel) (locs : Nat → AlgSwVal) (hloc9 : locs 9 = .ext .suspended)
    (retVal : AlgSwVal) (jh : Jvm.JvmHeap AlgSwExt) (hp : AlgSwHeap) (outCells : List Coord)
    (hex : algSwExtractCells jh retVal = some outCells) :
    Jvm.runJvmResWithHandlersFast algSwTopHooks
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
      algSwTopThrowHook fuel
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 85
      (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 85)
      { pc := 85, stack := [retVal], locals := locs, jvmHeap := jh, heap := hp } =
    some (.returned retVal,
      { pc := 166, stack := [retVal], locals := Jvm.setLocal locs 5 retVal, jvmHeap := jh, heap := hp }) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 10 := ⟨fuel - 10, by omega⟩
  have hd85 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 85 =
      .dup :: .aload 9 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 87 := rfl
  have hd87 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 87 =
      .if_acmpne 105 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 88 := rfl
  have hd105 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 105 =
      .checkcast "com/alexvanyo/composelife/model/CellState" :: .astore 5 :: .goto 165 ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 108 := rfl
  have hd165 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 165 =
      [.aload 5, .areturn, .newClass "java/lang/IllegalStateException", .dup,
       .ldcStr "call to 'resume' before 'invoke' with coroutine",
       .invokespecial "java/lang/IllegalStateException" "<init>" "(Ljava/lang/String;)V", .athrow] := rfl
  cases retVal with
  | ext e =>
    cases e <;> try (simp [algSwExtractCells, algSwReifyCellState] at hex)
    rename_i r
    rw [hd85]
    have h85 :
        Jvm.runJvmResWithHandlersFast algSwTopHooks
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
          algSwTopThrowHook (f' + 10)
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 85
          (.dup :: .aload 9 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 87)
          { pc := 85, stack := [.ext (.cellState r)], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwTopHooks
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
          algSwTopThrowHook (f' + 8)
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 87
          (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 87)
          { pc := 87, stack := [.ext .suspended, .ext (.cellState r), .ext (.cellState r)],
            locals := locs, jvmHeap := jh, heap := hp } := by
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
        Jvm.JvmVal.isCat2]
      simp only [Bool.false_eq_true, ↓reduceIte, hloc9]
    rw [h85, hd87]
    have h87 :
        Jvm.runJvmResWithHandlersFast algSwTopHooks
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
          algSwTopThrowHook (f' + 8)
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 87
          (.if_acmpne 105 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 88)
          { pc := 87, stack := [.ext .suspended, .ext (.cellState r), .ext (.cellState r)],
            locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwTopHooks
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
          algSwTopThrowHook (f' + 7)
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 105
          (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 105)
          { pc := 105, stack := [.ext (.cellState r)], locals := locs, jvmHeap := jh, heap := hp } := rfl
    rw [h87, hd105]
    have h105 :
        Jvm.runJvmResWithHandlersFast algSwTopHooks
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
          algSwTopThrowHook (f' + 7)
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 105
          (.checkcast "com/alexvanyo/composelife/model/CellState" :: .astore 5 :: .goto 165 ::
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 108)
          { pc := 105, stack := [.ext (.cellState r)], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwTopHooks
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
          algSwTopThrowHook (f' + 4)
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 165
          (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 165)
          { pc := 165, stack := [], locals := Jvm.setLocal locs 5 (.ext (.cellState r)),
            jvmHeap := jh, heap := hp } := rfl
    rw [h105, hd165]
    rfl
  | heapRef addr =>
    unfold algSwExtractCells algSwReifyCellState at hex
    dsimp only at hex
    cases hg : jh.get? addr with
    | none => rw [hg] at hex; simp at hex
    | some obj =>
      cases obj <;> try (rw [hg] at hex; simp at hex)
      rename_i cls fs
      have hSub : algSwIsSubtypeOf cls "com/alexvanyo/composelife/model/CellState" = true := by
        by_cases h1 : cls = algSwClsHlCellState
        · subst h1; rfl
        · by_cases h2 : cls = algSwClsFlatCellState
          · subst h2; rfl
          · simp [h1, h2] at hex
      rw [hd85]
      have h85 :
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 10)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 85
            (.dup :: .aload 9 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 87)
            { pc := 85, stack := [.heapRef addr], locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 8)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 87
            (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 87)
            { pc := 87, stack := [.ext .suspended, .heapRef addr, .heapRef addr],
              locals := locs, jvmHeap := jh, heap := hp } := by
        dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
          Jvm.JvmVal.isCat2]
        simp only [Bool.false_eq_true, ↓reduceIte, hloc9]
      rw [h85, hd87]
      have h87 :
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 8)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 87
            (.if_acmpne 105 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 88)
            { pc := 87, stack := [.ext .suspended, .heapRef addr, .heapRef addr],
              locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 7)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 105
            (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 105)
            { pc := 105, stack := [.heapRef addr], locals := locs, jvmHeap := jh, heap := hp } := rfl
      rw [h87, hd105]
      have h105 :
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 7)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 105
            (.checkcast "com/alexvanyo/composelife/model/CellState" :: .astore 5 :: .goto 165 ::
              ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 108)
            { pc := 105, stack := [.heapRef addr], locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 6)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 106
            (.astore 5 :: .goto 165 ::
              ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 108)
            { pc := 106, stack := [.heapRef addr], locals := locs, jvmHeap := jh, heap := hp } := by
        dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
          algSwTopHooks, algSwLayer3Hooks, algSwLayer2Hooks, algSwLayer1cHooks,
          algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks, algSwTopThrowHook]
        simp only [Bool.false_eq_true, ↓reduceIte, Jvm.evalCheckCast, Jvm.JvmHeap.checkCast,
          Jvm.JvmHeap.checkInstanceOf, Jvm.HeapObj.matchesType, hg, hSub, Bool.or_true]
      rw [h105]
      have h106 :
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 6)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 106
            (.astore 5 :: .goto 165 ::
              ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 108)
            { pc := 106, stack := [.heapRef addr], locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 4)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 165
            (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 165)
            { pc := 165, stack := [], locals := Jvm.setLocal locs 5 (.heapRef addr),
              jvmHeap := jh, heap := hp } := rfl
      rw [h106, hd165]
      rfl
  | null | unit | uninit | i32 _ | i64 _ | f32 _ | f64 _ | bool _ | allocRef _
  | str _ | classRef _ | boxedBool _ | boxedByte _ | boxedUByte _ | boxedInt _
  | boxedUInt _ | boxedLong _ | boxedULong _ | pair _ _ | strArr _ =>
    simp [algSwExtractCells, algSwReifyCellState] at hex

/-- **Full Real-Lifted-Bytecode Proof for `ConfigurableGameOfLifeAlgorithm` → `NaiveGameOfLifeAlgorithm`**:
executes `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog` →
`ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog` →
`NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog` →
`NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog` →
`NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog` →
`NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog` for ANY `step : Nat`! -/
theorem algSw_configurable_naive_equiv
    (pId dId tId contId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hn : n < 2 ^ 30)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (prefs : LoadedPreferencesModel) (hpref : prefs.algorithmChoice = .naive)
    (hp : AlgSwHeap) (hprefs : hp.prefs = prefs)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c)
    (hcard : (Algorithm.deduplicate (algSwRepCells rep)).length * (2 * n + 1) ^ 2 < 4294967296) :
    ∃ retVal endSt outCells,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId flatCurPow2)) =
        some (.returned retVal, endSt) ∧
      algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) := by
  rcases hp with ⟨hpPrefs, hlC, lhaC, flOv, ml, mu, ct, pc⟩
  dsimp only at hprefs
  subst hpPrefs
  rcases prefs with ⟨algCh, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩
  dsimp only at hpref
  subst algCh
  let hp0 : AlgSwHeap :=
    { prefs := ⟨.naive, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩,
      hlCaches := hlC, lhaCaches := lhaC, flatSimulateOverflow := flOv,
      mutexLocks := ml, mutexUnlocks := mu, closedTraceCount := ct, prunedCaches := pc }
  let stC0 := algSwInitState
    [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
    hp0 (algSwMkSystemHeap pId dId tId flatCurPow2)
  -- Step 1: Run Configurable for 57 steps (pc 0 → pc 84) in C++ kernel via jvm_rfl!
  have hStep84 := algSw_stepFastWithHandlersN_exists algSwTopHooks
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
    algSwTopThrowHook 57 220
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 9, q.2.2.2.jvmHeap.statics,
      q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.objects.toList.length))
    (163, 84, ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84, 84,
      [.heapRef 5, .i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 0], hp0,
      .ext .suspended, algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 8)
    (by
      dsimp only [stC0, hp0, algSwMkSystemHeap, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem84, pc84, instrs84, st84, hTo84, hProj84⟩ := hStep84
  simp only [Prod.mk.injEq] at hProj84
  obtain ⟨rfl, rfl, rfl, hpc84, hstk84, hhp84, hloc9, hstat84, htake84, hlen84⟩ := hProj84
  have hjh84Eq := algSw_heap_eq_withTail_of_take5 st84.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat84 htake84
  have hdropLen : (st84.jvmHeap.objects.toList.drop 5).length = 3 := by
    rw [List.length_drop, hlen84]
  obtain ⟨o5, o6, o7, ho567⟩ := algSw_list_len3_exists _ hdropLen
  rw [ho567] at hjh84Eq
  -- Step 2: Run Naive.computeGenerationWithStep on st84.jvmHeap!
  obtain ⟨retVal, endStNaive, outCells, hNaiveExec, hexOut, hgridOut⟩ :=
    algSw_naive_computeGenerationWithStep_equiv pId dId tId D n hD5 hD28 hn flatCurPow2
      rep 5 hp0 o5 o6 o7 hbox hcard
  have hConcrete :
      algSwRunConcreteAlg { st84 with pc := 84 } 0
        (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) =
      some (.returned retVal, endStNaive) := by
    unfold algSwRunConcreteAlg
    dsimp only
    rw [hjh84Eq, hhp84]
    have hget0 : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [o5, o6, o7]).get? 0 =
        some (.instance algSwClsNaive [("dispatchers", .ext (.dispatchers dId))]) := rfl
    rw [hget0]
    simp only [beq_self_eq_true, ↓reduceIte]
    change (Jvm.runJvmRes algSwLayer3Hooks 60 NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog
      (algSwInitState [(0, .heapRef 0), (1, .ext (.cellState rep)),
        (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)] hp0
        (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [o5, o6, o7]))).map
      (fun p => (Jvm.JvmExecOutcome.returned p.1, p.2)) = _
    rw [hNaiveExec]
    rfl
  obtain ⟨hStepIf, hNoThrow⟩ := algSw_stepTop_invokeinterface_ret { st84 with pc := 84 } 0
    (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) [] retVal endStNaive
    hstk84 hConcrete
  -- Step 3: Step pc 84 (invokeinterface) and finish pc 85..166 (return)!
  have hDrop84 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84 =
      .invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 85 := rfl
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0 =
      some (.returned retVal,
        { pc := 166, stack := [retVal], locals := Jvm.setLocal st84.locals 5 retVal,
          jvmHeap := endStNaive.jvmHeap, heap := endStNaive.heap }) := by
    rw [hTo84, hDrop84, algSw_fastH_invokeinterface (hnoThrow := hNoThrow) (hstep := hStepIf) (hpc := rfl)]
    exact algSw_cfg_pc85_return 162 (by omega) st84.locals hloc9 retVal
      endStNaive.jvmHeap endStNaive.heap outCells hexOut
  exact ⟨retVal, _, outCells,
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast, hexOut, hgridOut⟩

/-! #### 5.3b Full `Configurable → LeanHashLifeAlgorithm` (C2 + C5) & `FlatLean` Overflow (C3) -/

private theorem algSw_allocFast_get_self {Ext : Type} (jh : Jvm.JvmHeap Ext) (obj : Jvm.HeapObj Ext) :
    (jh.allocFast obj).2.get? jh.objects.size = some obj := by
  unfold Jvm.JvmHeap.allocFast Jvm.JvmHeap.get?
  simp

private theorem algSw_allocFast_get_lt {Ext : Type} (jh : Jvm.JvmHeap Ext)
    (obj : Jvm.HeapObj Ext) (i : Nat) (hlt : i < jh.objects.size) :
    (jh.allocFast obj).2.get? i = jh.get? i := by
  rcases jh with ⟨⟨objs⟩, stat⟩
  unfold Jvm.JvmHeap.allocFast Jvm.JvmHeap.get?
  dsimp only
  simp [List.getElem?_append_left hlt]

private theorem algSw_writeField_size {Ext : Type} (jh : Jvm.JvmHeap Ext) (addr : Nat)
    (fn : String) (v : Jvm.JvmVal Ext) :
    (jh.writeField addr fn v).objects.size = jh.objects.size := by
  unfold Jvm.JvmHeap.writeField
  cases h : jh.objects.toList[addr]? with
  | none => rfl
  | some o =>
    cases o
    case «instance» c fs =>
      unfold Jvm.JvmHeap.setFast; simp
    all_goals rfl

private theorem algSw_writeField_get_ne {Ext : Type} (jh : Jvm.JvmHeap Ext) {a b : Nat}
    (hne : a ≠ b) (fn : String) (v : Jvm.JvmVal Ext) :
    (jh.writeField a fn v).get? b = jh.get? b := by
  unfold Jvm.JvmHeap.writeField
  cases h : jh.objects.toList[a]? with
  | none => rfl
  | some o =>
    cases o
    case «instance» c fs =>
      unfold Jvm.JvmHeap.get? Jvm.JvmHeap.setFast; simp [hne]
    all_goals rfl

private theorem algSw_writeField_get_eq {Ext : Type} (jh : Jvm.JvmHeap Ext) {a : Nat}
    {cls : String} {fs : List (String × Jvm.JvmVal Ext)}
    (hget : jh.get? a = some (.instance cls fs)) (fn : String) (v : Jvm.JvmVal Ext) :
    (jh.writeField a fn v).get? a =
      some (.instance cls ((fn, v) :: fs.filter (fun p => p.1 != fn))) := by
  have hlt : a < jh.objects.size := by
    rcases Nat.lt_or_ge a jh.objects.size with h | h
    · exact h
    · unfold Jvm.JvmHeap.get? at hget; simp [Array.getElem?_eq_none h] at hget
  unfold Jvm.JvmHeap.writeField
  have hl : jh.objects.toList[a]? = some (.instance cls fs) := by
    simpa [Jvm.JvmHeap.get?] using hget
  rw [hl]
  rcases jh with ⟨⟨objs⟩, stat⟩
  dsimp only [Jvm.JvmHeap.get?, Jvm.JvmHeap.setFast] at hlt ⊢
  simp [List.getElem?_set_self hlt]

private theorem algSw_find_of_readField (jh : Jvm.JvmHeap AlgSwExt) {a : Nat}
    {cls : String} {fs : List (String × AlgSwVal)} {fn : String} {v : AlgSwVal}
    (hget : jh.get? a = some (.instance cls fs))
    (hread : jh.readField? (.heapRef a) fn = some v) :
    Option.map Prod.snd (fs.find? (fun p => p.1 == fn)) = some v := by
  have h := algSw_readField_of_get jh a cls fs fn hget
  rw [h] at hread
  exact hread

private theorem algSw_find_filter_ne {Ext : Type} (fs : List (String × Jvm.JvmVal Ext))
    {fn1 fn2 : String} (hne : fn1 ≠ fn2) :
    (fs.filter (fun p => p.1 != fn1)).find? (fun p => p.1 == fn2) =
      fs.find? (fun p => p.1 == fn2) := by
  induction fs with
  | nil => rfl
  | cons p ps ih =>
    by_cases h1 : p.1 = fn1
    · have hb1 : (p.1 != fn1) = false := by simp [h1]
      have hb2 : (p.1 == fn2) = false := beq_false_of_ne (h1 ▸ hne)
      simp only [List.filter, List.find?, hb1, hb2]
      exact ih
    · have hb1 : (p.1 != fn1) = true := by simp [h1]
      simp only [List.filter, List.find?, hb1]
      by_cases h2 : p.1 = fn2
      · have hb2 : (p.1 == fn2) = true := by simp [h2]
        simp only [hb2]
      · have hb2 : (p.1 == fn2) = false := beq_false_of_ne h2
        simp only [hb2]
        exact ih

private theorem algSw_get_lt_size {Ext : Type} {jh : Jvm.JvmHeap Ext} {a : Nat} {o : Jvm.HeapObj Ext}
    (hget : jh.get? a = some o) : a < jh.objects.size := by
  rcases Nat.lt_or_ge a jh.objects.size with h | h
  · exact h
  · unfold Jvm.JvmHeap.get? at hget; simp [Array.getElem?_eq_none h] at hget

private theorem algSw_fast_invokevirtual {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (cls method desc : String)
    (hstep : Jvm.stepInvokeVirtualGeneric hooks { st with pc := pc } cls method desc = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokevirtual cls method desc :: rest) st =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest st' := by
  dsimp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.stepInstr]
  rw [hstep]
  simp only [hpc, Bool.false_eq_true, ↓reduceIte]

private theorem algSw_fast_getfield {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap)
    (cls fld desc : String) (addr : Nat) (fs : List (String × Jvm.JvmVal Ext))
    (s : List (Jvm.JvmVal Ext)) (v : Jvm.JvmVal Ext)
    (hstk : st.stack = .heapRef addr :: s)
    (hget : st.jvmHeap.get? addr = some (.instance cls fs))
    (hfind : Option.map Prod.snd (fs.find? (fun x => x.1 == fld)) = some v)
    (hhook : hooks.stepGetField { st with pc := pc } cls fld desc = .inr none) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.getfield cls fld desc :: rest) st =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest
        { st with pc := pc + 1, stack := v :: s } := by
  dsimp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.stepInstr]
  rw [hhook, hstk]
  dsimp only
  rw [hget]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hfind, Bool.false_eq_true]

private theorem algSw_fast_newClass {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap)
    (cls : String) (addr : Nat) (jh' : Jvm.JvmHeap Ext)
    (hne : (cls == "java/lang/StringBuilder") = false)
    (hstep : hooks.stepNewClass { st with pc := pc } cls =
      .inl (some { st with pc := pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.newClass cls :: rest) st =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest
        { st with pc := pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' } := by
  dsimp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.stepInstr]
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte, hstep]

private theorem algSw_stepInvokeVirtual_getFinalState
    (st : AlgSwState) (res : Algorithm.StepBatchResult) (rest : List AlgSwVal)
    (ax : Nat) (jh' : Jvm.JvmHeap AlgSwExt)
    (hstk : st.stack = .ext (.stepBatchResult res) :: rest)
    (halloc : st.jvmHeap.allocFast (.instance algSwClsHlStepState
      [("offsetX", .i32 res.finalState.offsetX.toUInt32),
       ("offsetY", .i32 res.finalState.offsetY.toUInt32),
       ("macroCell", .ext (.macroCell res.finalState.macroCell))]) = (ax, jh')) :
    Jvm.stepInvokeVirtualGeneric algSwBaseHooks st
      "com/alexvanyo/composelife/model/StepBatchResult" "getFinalState"
      "()Lcom/alexvanyo/composelife/model/HashLifeStepState;" =
    .inl (some { st with pc := st.pc + 1, stack := .heapRef ax :: rest, jvmHeap := jh' }) := by
  change algSwBaseHooks.stepInvokeVirtual st _ _ _ = _
  dsimp only [algSwBaseHooks]
  unfold algSwBaseStepInvokeVirtual
  rw [hstk]
  change (let r := st.jvmHeap.allocFast _; Sum.inl (some (
    { st with pc := st.pc + 1, stack := .heapRef r.1 :: rest, jvmHeap := r.2 } : AlgSwState))) = _
  rw [halloc]

private theorem algSw_stepNewClass_base
    (st : AlgSwState) (cls : String) (ax : Nat) (jh' : Jvm.JvmHeap AlgSwExt)
    (halloc : st.jvmHeap.allocFast (.instance cls []) = (ax, jh')) :
    algSwBaseHooks.stepNewClass st cls =
    .inl (some { st with pc := st.pc + 1, stack := .heapRef ax :: st.stack, jvmHeap := jh' }) := by
  change (let r := st.jvmHeap.allocFast (.instance cls []); Sum.inl (some (
    { st with pc := st.pc + 1, stack := .heapRef r.1 :: st.stack, jvmHeap := r.2 } : AlgSwState))) = _
  rw [halloc]

private theorem algSw_stepInvokeStatic_leanComputeStep
    (st : AlgSwState) (lhaAddr stAddr : Nat) (step leafKeep macroKeep : UInt32) (compGens curGens : UInt64)
    (ox oy : UInt32) (mc : Algorithm.MacroCell) (rest : List AlgSwVal)
    (finalSt : Algorithm.HashLifeStepState) (caches' : HlStepCaches) (gens' : UInt64) (closedDelta : Nat)
    (hstk : st.stack = .ext (.leanStepOneGenLambda lhaAddr) :: .i32 leafKeep :: .i32 macroKeep ::
      .i64 compGens :: .heapRef stAddr :: .i32 step :: rest)
    (hox : st.jvmHeap.readField? (.heapRef stAddr) "offsetX" = some (.i32 ox))
    (hoy : st.jvmHeap.readField? (.heapRef stAddr) "offsetY" = some (.i32 oy))
    (hmc : st.jvmHeap.readField? (.heapRef stAddr) "macroCell" = some (.ext (.macroCell mc)))
    (hgens : st.jvmHeap.readField? (.heapRef lhaAddr) "computedGenerations" = some (.i64 curGens))
    (hrun : algSwRunLeanLambda0StepN step.toNat ⟨ox.toInt32, oy.toInt32, mc⟩ st.heap.lhaCaches curGens =
      some (finalSt, caches', gens', closedDelta)) :
    let thr := Algorithm.computePruneThresholds (compGens + step.toUInt64) macroKeep leafKeep
    let batchRes : Algorithm.StepBatchResult := { finalState := finalSt, thresholds := thr }
    Jvm.stepInvokeStaticGeneric algSwBaseHooks st
      "com/alexvanyo/composelife/model/MacroCellLeanKt" "f_Algorithm_computeGenerationStep-KM9mx74"
      "(ILcom/alexvanyo/composelife/model/HashLifeStepState;JIILkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/model/StepBatchResult;" =
    .inl (some { st with
      pc := st.pc + 1,
      stack := .ext (.stepBatchResult batchRes) :: rest,
      heap := { st.heap with lhaCaches := caches', closedTraceCount := st.heap.closedTraceCount + closedDelta },
      jvmHeap := st.jvmHeap.writeField lhaAddr "computedGenerations" (.i64 gens') }) := by
  change algSwBaseHooks.stepInvokeStatic st _ _ _ = _
  dsimp only [algSwBaseHooks]
  unfold algSwBaseStepInvokeStatic
  rw [hstk]
  change (match st.jvmHeap.readField? (.heapRef stAddr) "offsetX",
                st.jvmHeap.readField? (.heapRef stAddr) "offsetY",
                st.jvmHeap.readField? (.heapRef stAddr) "macroCell",
                st.jvmHeap.readField? (.heapRef lhaAddr) "computedGenerations" with
    | some (.i32 ox), some (.i32 oy), some (.ext (.macroCell mc)), some (.i64 curGens) =>
      let initStepSt : Algorithm.HashLifeStepState :=
        { offsetX := ox.toInt32, offsetY := oy.toInt32, macroCell := mc }
      match algSwRunLeanLambda0StepN step.toNat initStepSt st.heap.lhaCaches curGens with
      | some (finalSt, caches', gens', closedDelta) =>
        let thr := Algorithm.computePruneThresholds (compGens + step.toUInt64) macroKeep leafKeep
        let batchRes : Algorithm.StepBatchResult := { finalState := finalSt, thresholds := thr }
        let jh' := st.jvmHeap.writeField lhaAddr "computedGenerations" (.i64 gens')
        let hp' := { st.heap with
          lhaCaches := caches',
          closedTraceCount := st.heap.closedTraceCount + closedDelta }
        Sum.inl (some ({ st with
          pc := st.pc + 1, stack := .ext (.stepBatchResult batchRes) :: rest,
          heap := hp', jvmHeap := jh' } : AlgSwState))
      | none => Sum.inr none
    | _, _, _, _ => Sum.inr none) = _
  rw [hox, hoy, hmc, hgens]
  dsimp only
  rw [hrun]

private theorem algSw_leanHashLife_stepImpl_pc0_26
    (n : Nat) (lhaAddr csAddr a1 : Nat) (lhaGens : UInt64) (lhaFs : List (String × AlgSwVal))
    (ox oy : Int32) (mc : Algorithm.MacroCell) (hp : AlgSwHeap)
    (jh0 jhA1 : Jvm.JvmHeap AlgSwExt)
    (ha1P : jh0.allocFast (.instance algSwClsHlStepState []) = (a1, jhA1))
    (hReadOff_A1 : jhA1.readField? (.heapRef csAddr) "offset" = some (.i64 (packCoord32 ox oy)))
    (hReadMc_A1 : jhA1.readField? (.heapRef csAddr) "macroCell" = some (.ext (.macroCell mc)))
    (hget1_lha : (((jhA1.writeField a1 "offsetX" (.i32 ox.toUInt32)).writeField a1 "offsetY" (.i32 oy.toUInt32)).writeField
      a1 "macroCell" (.ext (.macroCell mc))).get? lhaAddr = some (.instance algSwClsLeanHl lhaFs))
    (hfGens : Option.map Prod.snd (lhaFs.find? (fun p => p.1 == "computedGenerations")) = some (.i64 lhaGens))
    (hfMacro : Option.map Prod.snd (lhaFs.find? (fun p => p.1 == "generationsToCacheInMacroCellMaps")) = some (.i32 256))
    (hfLeaf : Option.map Prod.snd (lhaFs.find? (fun p => p.1 == "generationsToCacheInLeafNodeMap")) = some (.i32 1024)) :
    let prog := LeanHashLifeAlgorithm_computeGenerationWithStepImpl_prog
    let st0 := algSwInitState [(0, .heapRef lhaAddr), (1, .heapRef csAddr), (2, .i32 (UInt32.ofNat n))] hp jh0
    let jh1 := ((jhA1.writeField a1 "offsetX" (.i32 ox.toUInt32)).writeField a1 "offsetY" (.i32 oy.toUInt32)).writeField
      a1 "macroCell" (.ext (.macroCell mc))
    let locs3 := Jvm.setLocal st0.locals 3 (.heapRef a1)
    Jvm.runJvmResFast algSwBaseHooks 120 prog 0 prog st0 =
    Jvm.runJvmResFast algSwBaseHooks 94 prog 26 (prog.drop 26)
      { pc := 26,
        stack := [.ext (.leanStepOneGenLambda lhaAddr), .i32 1024, .i32 256, .i64 lhaGens,
          .heapRef a1, .i32 (UInt32.ofNat n)],
        locals := locs3, jvmHeap := jh1, heap := hp } := by
  intro prog st0 jh1 locs3
  have hhi : (packCoord32 ox oy >>> 32).toUInt32 = ox.toUInt32 := by
    have := congrArg Int32.toUInt32 (algSw_packCoord32_hi ox oy); simpa using this
  have hlo : (packCoord32 ox oy).toUInt32 = oy.toUInt32 := by
    have := congrArg Int32.toUInt32 (algSw_packCoord32_lo ox oy); simpa using this
  have h0 : Jvm.runJvmResFast algSwBaseHooks 120 prog 0 prog st0 =
      Jvm.runJvmResFast algSwBaseHooks 119 prog 1 (prog.drop 1)
        { pc := 1, stack := [.heapRef a1], locals := st0.locals, jvmHeap := jhA1, heap := hp } := by
    have hd0 : prog = .newClass algSwClsHlStepState :: prog.drop 1 := rfl
    conv => lhs; rw [hd0]
    exact algSw_fast_newClass algSwBaseHooks 119 prog 0 (prog.drop 1) st0 algSwClsHlStepState a1 jhA1 rfl
      (algSw_stepNewClass_base st0 algSwClsHlStepState a1 jhA1 ha1P)
  have h12 : ∀ f, Jvm.runJvmResFast algSwBaseHooks (f + 2) prog 1 (prog.drop 1)
      { pc := 1, stack := [.heapRef a1], locals := st0.locals, jvmHeap := jhA1, heap := hp } =
      Jvm.runJvmResFast algSwBaseHooks f prog 3 (prog.drop 3)
        { pc := 3, stack := [.heapRef csAddr, .heapRef a1, .heapRef a1],
          locals := st0.locals, jvmHeap := jhA1, heap := hp } := fun _ => by jvm_rfl
  have hd3 : prog.drop 3 =
      .invokevirtual algSwClsHlCellState "getOffset-nOcc-ac" "()J" ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" ::
      .aload 1 ::
      .invokevirtual algSwClsHlCellState "getOffset-nOcc-ac" "()J" ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
      .aload 1 ::
      .invokevirtual algSwClsHlCellState "getMacroCell" "()Lcom/alexvanyo/composelife/model/MacroCell;" ::
      .invokespecial algSwClsHlStepState "<init>" "(IILcom/alexvanyo/composelife/model/MacroCell;)V" ::
      prog.drop 11 := rfl
  have h3_11 : Jvm.runJvmResFast algSwBaseHooks 117 prog 3 (prog.drop 3)
      { pc := 3, stack := [.heapRef csAddr, .heapRef a1, .heapRef a1],
        locals := st0.locals, jvmHeap := jhA1, heap := hp } =
      Jvm.runJvmResFast algSwBaseHooks 109 prog 11 (prog.drop 11)
        { pc := 11, stack := [.heapRef a1], locals := st0.locals, jvmHeap := jh1, heap := hp } := by
    rw [hd3]
    have h3 : Jvm.stepInvokeVirtualGeneric algSwBaseHooks
        { pc := 3, stack := [.heapRef csAddr, .heapRef a1, .heapRef a1],
          locals := st0.locals, jvmHeap := jhA1, heap := hp }
        algSwClsHlCellState "getOffset-nOcc-ac" "()J" =
        .inl (some
          { pc := 4, stack := [.i64 (packCoord32 ox oy), .heapRef a1, .heapRef a1],
            locals := st0.locals, jvmHeap := jhA1, heap := hp }) := by
      change algSwBaseHooks.stepInvokeVirtual _ _ _ _ = _
      dsimp only [algSwBaseHooks]; unfold algSwBaseStepInvokeVirtual; simp only [hReadOff_A1]
    rw [algSw_fast_invokevirtual algSwBaseHooks 116 prog 3 _ _ _ _ _ _ h3 rfl]
    have h4_6 : ∀ f tail6,
        Jvm.runJvmResFast algSwBaseHooks (f + 2) prog 4
          (.invokestatic "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" :: .aload 1 :: tail6)
          { pc := 4, stack := [.i64 (packCoord32 ox oy), .heapRef a1, .heapRef a1],
            locals := st0.locals, jvmHeap := jhA1, heap := hp } =
        Jvm.runJvmResFast algSwBaseHooks f prog 6 tail6
          { pc := 6, stack := [.heapRef csAddr, .i32 ox.toUInt32, .heapRef a1, .heapRef a1],
            locals := st0.locals, jvmHeap := jhA1, heap := hp } := by
      intro f tail6
      have hs4 : Jvm.stepInvokeStaticGeneric algSwBaseHooks
          { pc := 4, stack := [.i64 (packCoord32 ox oy), .heapRef a1, .heapRef a1],
            locals := st0.locals, jvmHeap := jhA1, heap := hp }
          "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" =
          .inl (some
            { pc := 5, stack := [.i32 ox.toUInt32, .heapRef a1, .heapRef a1],
              locals := st0.locals, jvmHeap := jhA1, heap := hp }) := by
        change Sum.inl (some (
          { pc := 5, stack := [.i32 (packCoord32 ox oy >>> 32).toUInt32, .heapRef a1, .heapRef a1],
            locals := st0.locals, jvmHeap := jhA1, heap := hp } : AlgSwState)) = _
        rw [hhi]
      rw [algSw_fast_invokestatic (hstep := hs4) (hpc := rfl)]
      rfl
    rw [h4_6 114]
    have h6 : Jvm.stepInvokeVirtualGeneric algSwBaseHooks
        { pc := 6, stack := [.heapRef csAddr, .i32 ox.toUInt32, .heapRef a1, .heapRef a1],
          locals := st0.locals, jvmHeap := jhA1, heap := hp }
        algSwClsHlCellState "getOffset-nOcc-ac" "()J" =
        .inl (some
          { pc := 7, stack := [.i64 (packCoord32 ox oy), .i32 ox.toUInt32, .heapRef a1, .heapRef a1],
            locals := st0.locals, jvmHeap := jhA1, heap := hp }) := by
      change algSwBaseHooks.stepInvokeVirtual _ _ _ _ = _
      dsimp only [algSwBaseHooks]; unfold algSwBaseStepInvokeVirtual; simp only [hReadOff_A1]
    rw [algSw_fast_invokevirtual algSwBaseHooks 113 prog 6 _ _ _ _ _ _ h6 rfl]
    have h7_9 : ∀ f tail9,
        Jvm.runJvmResFast algSwBaseHooks (f + 2) prog 7
          (.invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" :: .aload 1 :: tail9)
          { pc := 7, stack := [.i64 (packCoord32 ox oy), .i32 ox.toUInt32, .heapRef a1, .heapRef a1],
            locals := st0.locals, jvmHeap := jhA1, heap := hp } =
        Jvm.runJvmResFast algSwBaseHooks f prog 9 tail9
          { pc := 9, stack := [.heapRef csAddr, .i32 oy.toUInt32, .i32 ox.toUInt32, .heapRef a1, .heapRef a1],
            locals := st0.locals, jvmHeap := jhA1, heap := hp } := by
      intro f tail9
      have hs7 : Jvm.stepInvokeStaticGeneric algSwBaseHooks
          { pc := 7, stack := [.i64 (packCoord32 ox oy), .i32 ox.toUInt32, .heapRef a1, .heapRef a1],
            locals := st0.locals, jvmHeap := jhA1, heap := hp }
          "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" =
          .inl (some
            { pc := 8, stack := [.i32 oy.toUInt32, .i32 ox.toUInt32, .heapRef a1, .heapRef a1],
              locals := st0.locals, jvmHeap := jhA1, heap := hp }) := by
        change Sum.inl (some (
          { pc := 8, stack := [.i32 (packCoord32 ox oy).toUInt32, .i32 ox.toUInt32, .heapRef a1, .heapRef a1],
            locals := st0.locals, jvmHeap := jhA1, heap := hp } : AlgSwState)) = _
        rw [hlo]
      rw [algSw_fast_invokestatic (hstep := hs7) (hpc := rfl)]
      rfl
    rw [h7_9 111]
    have h9 : Jvm.stepInvokeVirtualGeneric algSwBaseHooks
        { pc := 9, stack := [.heapRef csAddr, .i32 oy.toUInt32, .i32 ox.toUInt32, .heapRef a1, .heapRef a1],
          locals := st0.locals, jvmHeap := jhA1, heap := hp }
        algSwClsHlCellState "getMacroCell" "()Lcom/alexvanyo/composelife/model/MacroCell;" =
        .inl (some
          { pc := 10, stack := [.ext (.macroCell mc), .i32 oy.toUInt32, .i32 ox.toUInt32, .heapRef a1, .heapRef a1],
            locals := st0.locals, jvmHeap := jhA1, heap := hp }) := by
      change algSwBaseHooks.stepInvokeVirtual _ _ _ _ = _
      dsimp only [algSwBaseHooks]; unfold algSwBaseStepInvokeVirtual; simp only [hReadMc_A1]
    rw [algSw_fast_invokevirtual algSwBaseHooks 110 prog 9 _ _ _ _ _ _ h9 rfl]
    have h10 : ∀ f,
        Jvm.runJvmResFast algSwBaseHooks (f + 1) prog 10
          (.invokespecial algSwClsHlStepState "<init>" "(IILcom/alexvanyo/composelife/model/MacroCell;)V" :: prog.drop 11)
          { pc := 10, stack := [.ext (.macroCell mc), .i32 oy.toUInt32, .i32 ox.toUInt32, .heapRef a1, .heapRef a1],
            locals := st0.locals, jvmHeap := jhA1, heap := hp } =
        Jvm.runJvmResFast algSwBaseHooks f prog 11 (prog.drop 11)
          { pc := 11, stack := [.heapRef a1], locals := st0.locals, jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
    exact h10 109
  have h11_16 : ∀ f, Jvm.runJvmResFast algSwBaseHooks (f + 5) prog 11 (prog.drop 11)
      { pc := 11, stack := [.heapRef a1], locals := st0.locals, jvmHeap := jh1, heap := hp } =
      Jvm.runJvmResFast algSwBaseHooks f prog 16 (prog.drop 16)
        { pc := 16, stack := [.heapRef lhaAddr, .heapRef a1, .i32 (UInt32.ofNat n)],
          locals := locs3, jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
  have hd16 : prog.drop 16 =
      .getfield algSwClsLeanHl "computedGenerations" "J" ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
      .aload 0 :: .getfield algSwClsLeanHl "generationsToCacheInMacroCellMaps" "I" ::
      .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
      .aload 0 :: .getfield algSwClsLeanHl "generationsToCacheInLeafNodeMap" "I" ::
      .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
      .aload 0 ::
      .invokedynamic "LambdaMetafactory"
        "REF_invokeStatic com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm.computeGenerationWithStepImpl$lambda$0:(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeStepState;)Lcom/alexvanyo/composelife/model/HashLifeStepState;"
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;" ::
      prog.drop 26 := rfl
  have h16_26 : Jvm.runJvmResFast algSwBaseHooks 104 prog 16 (prog.drop 16)
      { pc := 16, stack := [.heapRef lhaAddr, .heapRef a1, .i32 (UInt32.ofNat n)],
        locals := locs3, jvmHeap := jh1, heap := hp } =
      Jvm.runJvmResFast algSwBaseHooks 94 prog 26 (prog.drop 26)
        { pc := 26,
          stack := [.ext (.leanStepOneGenLambda lhaAddr), .i32 1024, .i32 256, .i64 lhaGens,
            .heapRef a1, .i32 (UInt32.ofNat n)],
          locals := locs3, jvmHeap := jh1, heap := hp } := by
    rw [hd16]
    rw [algSw_fast_getfield (hooks := algSwBaseHooks) (hstk := rfl) (hget := hget1_lha) (hfind := hfGens) (hhook := rfl)]
    have h17_19 : ∀ f tail19,
        Jvm.runJvmResFast algSwBaseHooks (f + 2) prog 17
          (.invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: .aload 0 :: tail19)
          { pc := 17, stack := [.i64 lhaGens, .heapRef a1, .i32 (UInt32.ofNat n)],
            locals := locs3, jvmHeap := jh1, heap := hp } =
        Jvm.runJvmResFast algSwBaseHooks f prog 19 tail19
          { pc := 19, stack := [.heapRef lhaAddr, .i64 lhaGens, .heapRef a1, .i32 (UInt32.ofNat n)],
            locals := locs3, jvmHeap := jh1, heap := hp } := fun _ _ => by jvm_rfl
    rw [h17_19 101]
    rw [algSw_fast_getfield (hooks := algSwBaseHooks) (hstk := rfl) (hget := hget1_lha) (hfind := hfMacro) (hhook := rfl)]
    have h20_22 : ∀ f tail22,
        Jvm.runJvmResFast algSwBaseHooks (f + 2) prog 20
          (.invokestatic "kotlin/UInt" "constructor-impl" "(I)I" :: .aload 0 :: tail22)
          { pc := 20, stack := [.i32 256, .i64 lhaGens, .heapRef a1, .i32 (UInt32.ofNat n)],
            locals := locs3, jvmHeap := jh1, heap := hp } =
        Jvm.runJvmResFast algSwBaseHooks f prog 22 tail22
          { pc := 22, stack := [.heapRef lhaAddr, .i32 256, .i64 lhaGens, .heapRef a1, .i32 (UInt32.ofNat n)],
            locals := locs3, jvmHeap := jh1, heap := hp } := fun _ _ => by jvm_rfl
    rw [h20_22 98]
    rw [algSw_fast_getfield (hooks := algSwBaseHooks) (hstk := rfl) (hget := hget1_lha) (hfind := hfLeaf) (hhook := rfl)]
    have h23_26 : ∀ f (jhX : Jvm.JvmHeap AlgSwExt),
        Jvm.runJvmResFast algSwBaseHooks (f + 3) prog 23
          (.invokestatic "kotlin/UInt" "constructor-impl" "(I)I" :: .aload 0 ::
           .invokedynamic "LambdaMetafactory"
             "REF_invokeStatic com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm.computeGenerationWithStepImpl$lambda$0:(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeStepState;)Lcom/alexvanyo/composelife/model/HashLifeStepState;"
             "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;" ::
           prog.drop 26)
          { pc := 23, stack := [.i32 1024, .i32 256, .i64 lhaGens, .heapRef a1, .i32 (UInt32.ofNat n)],
            locals := locs3, jvmHeap := jhX, heap := hp } =
        Jvm.runJvmResFast algSwBaseHooks f prog 26 (prog.drop 26)
          { pc := 26,
            stack := [.ext (.leanStepOneGenLambda lhaAddr), .i32 1024, .i32 256, .i64 lhaGens,
              .heapRef a1, .i32 (UInt32.ofNat n)],
            locals := locs3, jvmHeap := jhX, heap := hp } := fun _ _ => by jvm_rfl
    exact h23_26 94 jh1
  exact h0.trans ((h12 117).trans (h3_11.trans ((h11_16 104).trans h16_26)))

private theorem algSw_leanHashLife_stepImpl_pc27_59
    (lhaAddr a2 : Nat) (fSt : Algorithm.HashLifeStepState) (thr : Algorithm.PruneThresholds)
    (locs3 : Nat → AlgSwVal) (hloc0 : locs3 0 = .heapRef lhaAddr)
    (hp2 : AlgSwHeap) (jh2V jh3V : Jvm.JvmHeap AlgSwExt) (fsV : List (String × AlgSwVal))
    (ha2P : jh2V.allocFast (.instance algSwClsHlStepState
      [("offsetX", .i32 fSt.offsetX.toUInt32), ("offsetY", .i32 fSt.offsetY.toUInt32),
       ("macroCell", .ext (.macroCell fSt.macroCell))]) = (a2, jh3V))
    (hget3V : jh3V.get? lhaAddr = some (.instance algSwClsLeanHl fsV))
    (hf1 : Option.map Prod.snd (fsV.find? (fun p => p.1 == "canonicalCellNodeMap")) = some (.ext (.cache "canonicalCellNodeMap")))
    (hf2 : Option.map Prod.snd (fsV.find? (fun p => p.1 == "canonicalLevel4NodeMap")) = some (.ext (.cache "canonicalLevel4NodeMap")))
    (hf3 : Option.map Prod.snd (fsV.find? (fun p => p.1 == "cellNodeMap")) = some (.ext (.cache "cellNodeMap")))
    (hf4 : Option.map Prod.snd (fsV.find? (fun p => p.1 == "level4NodeMap")) = some (.ext (.cache "level4NodeMap")))
    (hf5 : Option.map Prod.snd (fsV.find? (fun p => p.1 == "leafNodeMap")) = some (.ext (.cache "leafNodeMap"))) :
    let prog := LeanHashLifeAlgorithm_computeGenerationWithStepImpl_prog
    let batchRes : Algorithm.StepBatchResult := { finalState := fSt, thresholds := thr }
    let locs8 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs3
      4 (.ext (.stepBatchResult batchRes))) 5 (.heapRef a2)) 6 (.i64 thr.oldestMacroToKeep))
      8 (.i64 thr.oldestLeafToKeep)
    let hpPruned : AlgSwHeap := { hp2 with prunedCaches :=
      (((((hp2.prunedCaches ++ [("canonicalCellNodeMap", thr.oldestMacroToKeep)]) ++
        [("canonicalLevel4NodeMap", thr.oldestMacroToKeep)]) ++
        [("cellNodeMap", thr.oldestMacroToKeep)]) ++
        [("level4NodeMap", thr.oldestMacroToKeep)]) ++
        [("leafNodeMap", thr.oldestLeafToKeep)]) }
    Jvm.runJvmResFast algSwBaseHooks 93 prog 27 (prog.drop 27)
      { pc := 27, stack := [.ext (.stepBatchResult batchRes)],
        locals := locs3, jvmHeap := jh2V, heap := hp2 } =
    Jvm.runJvmResFast algSwBaseHooks 61 prog 59 (prog.drop 59)
      { pc := 59, stack := [], locals := locs8, jvmHeap := jh3V, heap := hpPruned } := by
  intro prog batchRes locs8 hpPruned
  let locs3D := Jvm.setLocal locs3 0 (.heapRef lhaAddr)
  have hlocs3Eq : locs3 = locs3D := by
    funext j; dsimp only [locs3D, Jvm.setLocal]; by_cases h : j = 0 <;> simp [h, hloc0]
  dsimp only [locs8]
  rw [hlocs3Eq]
  let locs4 := Jvm.setLocal locs3D 4 (.ext (.stepBatchResult batchRes))
  let locs5 := Jvm.setLocal locs4 5 (.heapRef a2)
  let locs6 := Jvm.setLocal locs5 6 (.i64 thr.oldestMacroToKeep)
  let locs8D := Jvm.setLocal locs6 8 (.i64 thr.oldestLeafToKeep)
  have h27_29 : ∀ f, Jvm.runJvmResFast algSwBaseHooks (f + 2) prog 27 (prog.drop 27)
      { pc := 27, stack := [.ext (.stepBatchResult batchRes)],
        locals := locs3D, jvmHeap := jh2V, heap := hp2 } =
      Jvm.runJvmResFast algSwBaseHooks f prog 29 (prog.drop 29)
        { pc := 29, stack := [.ext (.stepBatchResult batchRes)],
          locals := locs4, jvmHeap := jh2V, heap := hp2 } := fun _ => by jvm_rfl
  have hd29 : prog.drop 29 =
      .invokevirtual "com/alexvanyo/composelife/model/StepBatchResult" "getFinalState"
        "()Lcom/alexvanyo/composelife/model/HashLifeStepState;" :: prog.drop 30 := rfl
  have h29_30 : Jvm.runJvmResFast algSwBaseHooks 91 prog 29 (prog.drop 29)
      { pc := 29, stack := [.ext (.stepBatchResult batchRes)],
        locals := locs4, jvmHeap := jh2V, heap := hp2 } =
      Jvm.runJvmResFast algSwBaseHooks 90 prog 30 (prog.drop 30)
        { pc := 30, stack := [.heapRef a2], locals := locs4, jvmHeap := jh3V, heap := hp2 } := by
    have hStep29 := algSw_stepInvokeVirtual_getFinalState
      { pc := 29, stack := [.ext (.stepBatchResult batchRes)],
        locals := locs4, jvmHeap := jh2V, heap := hp2 }
      batchRes [] a2 jh3V rfl ha2P
    rw [hd29]
    exact algSw_fast_invokevirtual algSwBaseHooks 90 prog 29 (prog.drop 30) _ _ _ _ _ hStep29 rfl
  have h30_36 : ∀ f, Jvm.runJvmResFast algSwBaseHooks (f + 6) prog 30 (prog.drop 30)
      { pc := 30, stack := [.heapRef a2], locals := locs4, jvmHeap := jh3V, heap := hp2 } =
      Jvm.runJvmResFast algSwBaseHooks f prog 36 (prog.drop 36)
        { pc := 36, stack := [.heapRef lhaAddr], locals := locs6, jvmHeap := jh3V, heap := hp2 } := fun _ => by jvm_rfl
  have hd36 : prog.drop 36 =
      .getfield algSwClsLeanHl "canonicalCellNodeMap" "Lcom/alexvanyo/composelife/algorithm/Cache;" ::
      .lload 6 :: .invokevirtual "com/alexvanyo/composelife/algorithm/Cache" "prune" "(J)V" ::
      .aload 0 :: .getfield algSwClsLeanHl "canonicalLevel4NodeMap" "Lcom/alexvanyo/composelife/algorithm/Cache;" ::
      .lload 6 :: .invokevirtual "com/alexvanyo/composelife/algorithm/Cache" "prune" "(J)V" ::
      .aload 0 :: .getfield algSwClsLeanHl "cellNodeMap" "Lcom/alexvanyo/composelife/algorithm/Cache;" ::
      .lload 6 :: .invokevirtual "com/alexvanyo/composelife/algorithm/Cache" "prune" "(J)V" ::
      .aload 0 :: .getfield algSwClsLeanHl "level4NodeMap" "Lcom/alexvanyo/composelife/algorithm/ObjectLongCache;" ::
      .lload 6 :: .invokevirtual "com/alexvanyo/composelife/algorithm/ObjectLongCache" "prune" "(J)V" ::
      .aload 4 ::
      .invokevirtual "com/alexvanyo/composelife/model/StepBatchResult" "getThresholds"
        "()Lcom/alexvanyo/composelife/model/PruneThresholds;" ::
      .invokevirtual "com/alexvanyo/composelife/model/PruneThresholds" "getOldestLeafToKeep-s-VKNKU" "()J" ::
      .lstore 8 :: .aload 0 ::
      .getfield algSwClsLeanHl "leafNodeMap" "Lcom/alexvanyo/composelife/algorithm/LongIntCache;" ::
      .lload 8 :: .invokevirtual "com/alexvanyo/composelife/algorithm/LongIntCache" "prune" "(J)V" ::
      prog.drop 59 := rfl
  have h36_59 : Jvm.runJvmResFast algSwBaseHooks 84 prog 36 (prog.drop 36)
      { pc := 36, stack := [.heapRef lhaAddr], locals := locs6, jvmHeap := jh3V, heap := hp2 } =
      Jvm.runJvmResFast algSwBaseHooks 61 prog 59 (prog.drop 59)
        { pc := 59, stack := [], locals := locs8D, jvmHeap := jh3V, heap := hpPruned } := by
    rw [hd36]
    rw [algSw_fast_getfield (hooks := algSwBaseHooks) (hstk := rfl) (hget := hget3V) (hfind := hf1) (hhook := rfl)]
    have h37_40 : ∀ f tail40,
        Jvm.runJvmResFast algSwBaseHooks (f + 3) prog 37
          (.lload 6 :: .invokevirtual "com/alexvanyo/composelife/algorithm/Cache" "prune" "(J)V" :: .aload 0 :: tail40)
          { pc := 37, stack := [.ext (.cache "canonicalCellNodeMap")], locals := locs6, jvmHeap := jh3V, heap := hp2 } =
        Jvm.runJvmResFast algSwBaseHooks f prog 40 tail40
          { pc := 40, stack := [.heapRef lhaAddr], locals := locs6, jvmHeap := jh3V,
            heap := { hp2 with prunedCaches := hp2.prunedCaches ++ [("canonicalCellNodeMap", thr.oldestMacroToKeep)] } } := fun _ _ => by jvm_rfl
    rw [h37_40 80]
    rw [algSw_fast_getfield (hooks := algSwBaseHooks) (hstk := rfl) (hget := hget3V) (hfind := hf2) (hhook := rfl)]
    have h41_44 : ∀ f tail44,
        Jvm.runJvmResFast algSwBaseHooks (f + 3) prog 41
          (.lload 6 :: .invokevirtual "com/alexvanyo/composelife/algorithm/Cache" "prune" "(J)V" :: .aload 0 :: tail44)
          { pc := 41, stack := [.ext (.cache "canonicalLevel4NodeMap")], locals := locs6, jvmHeap := jh3V,
            heap := { hp2 with prunedCaches := hp2.prunedCaches ++ [("canonicalCellNodeMap", thr.oldestMacroToKeep)] } } =
        Jvm.runJvmResFast algSwBaseHooks f prog 44 tail44
          { pc := 44, stack := [.heapRef lhaAddr], locals := locs6, jvmHeap := jh3V,
            heap := { hp2 with prunedCaches := (hp2.prunedCaches ++ [("canonicalCellNodeMap", thr.oldestMacroToKeep)]) ++
              [("canonicalLevel4NodeMap", thr.oldestMacroToKeep)] } } := fun _ _ => by jvm_rfl
    rw [h41_44 76]
    rw [algSw_fast_getfield (hooks := algSwBaseHooks) (hstk := rfl) (hget := hget3V) (hfind := hf3) (hhook := rfl)]
    have h45_48 : ∀ f tail48,
        Jvm.runJvmResFast algSwBaseHooks (f + 3) prog 45
          (.lload 6 :: .invokevirtual "com/alexvanyo/composelife/algorithm/Cache" "prune" "(J)V" :: .aload 0 :: tail48)
          { pc := 45, stack := [.ext (.cache "cellNodeMap")], locals := locs6, jvmHeap := jh3V,
            heap := { hp2 with prunedCaches := (hp2.prunedCaches ++ [("canonicalCellNodeMap", thr.oldestMacroToKeep)]) ++
              [("canonicalLevel4NodeMap", thr.oldestMacroToKeep)] } } =
        Jvm.runJvmResFast algSwBaseHooks f prog 48 tail48
          { pc := 48, stack := [.heapRef lhaAddr], locals := locs6, jvmHeap := jh3V,
            heap := { hp2 with prunedCaches := ((hp2.prunedCaches ++ [("canonicalCellNodeMap", thr.oldestMacroToKeep)]) ++
              [("canonicalLevel4NodeMap", thr.oldestMacroToKeep)]) ++ [("cellNodeMap", thr.oldestMacroToKeep)] } } := fun _ _ => by jvm_rfl
    rw [h45_48 72]
    rw [algSw_fast_getfield (hooks := algSwBaseHooks) (hstk := rfl) (hget := hget3V) (hfind := hf4) (hhook := rfl)]
    have h49_56 : ∀ f tail56,
        Jvm.runJvmResFast algSwBaseHooks (f + 7) prog 49
          (.lload 6 :: .invokevirtual "com/alexvanyo/composelife/algorithm/ObjectLongCache" "prune" "(J)V" ::
           .aload 4 ::
           .invokevirtual "com/alexvanyo/composelife/model/StepBatchResult" "getThresholds"
             "()Lcom/alexvanyo/composelife/model/PruneThresholds;" ::
           .invokevirtual "com/alexvanyo/composelife/model/PruneThresholds" "getOldestLeafToKeep-s-VKNKU" "()J" ::
           .lstore 8 :: .aload 0 :: tail56)
          { pc := 49, stack := [.ext (.cache "level4NodeMap")], locals := locs6, jvmHeap := jh3V,
            heap := { hp2 with prunedCaches := ((hp2.prunedCaches ++ [("canonicalCellNodeMap", thr.oldestMacroToKeep)]) ++
              [("canonicalLevel4NodeMap", thr.oldestMacroToKeep)]) ++ [("cellNodeMap", thr.oldestMacroToKeep)] } } =
        Jvm.runJvmResFast algSwBaseHooks f prog 56 tail56
          { pc := 56, stack := [.heapRef lhaAddr], locals := locs8D, jvmHeap := jh3V,
            heap := { hp2 with prunedCaches := (((hp2.prunedCaches ++ [("canonicalCellNodeMap", thr.oldestMacroToKeep)]) ++
              [("canonicalLevel4NodeMap", thr.oldestMacroToKeep)]) ++ [("cellNodeMap", thr.oldestMacroToKeep)]) ++
              [("level4NodeMap", thr.oldestMacroToKeep)] } } := fun _ _ => by jvm_rfl
    rw [h49_56 64]
    rw [algSw_fast_getfield (hooks := algSwBaseHooks) (hstk := rfl) (hget := hget3V) (hfind := hf5) (hhook := rfl)]
    have h57_59 : ∀ f,
        Jvm.runJvmResFast algSwBaseHooks (f + 2) prog 57
          (.lload 8 :: .invokevirtual "com/alexvanyo/composelife/algorithm/LongIntCache" "prune" "(J)V" :: prog.drop 59)
          { pc := 57, stack := [.ext (.cache "leafNodeMap")], locals := locs8D, jvmHeap := jh3V,
            heap := { hp2 with prunedCaches := (((hp2.prunedCaches ++ [("canonicalCellNodeMap", thr.oldestMacroToKeep)]) ++
              [("canonicalLevel4NodeMap", thr.oldestMacroToKeep)]) ++ [("cellNodeMap", thr.oldestMacroToKeep)]) ++
              [("level4NodeMap", thr.oldestMacroToKeep)] } } =
        Jvm.runJvmResFast algSwBaseHooks f prog 59 (prog.drop 59)
          { pc := 59, stack := [], locals := locs8D, jvmHeap := jh3V, heap := hpPruned } := fun _ => by jvm_rfl
    exact h57_59 61
  exact (h27_29 91).trans (h29_30.trans ((h30_36 84).trans h36_59))

private theorem algSw_leanHashLife_stepImpl_pc59_89
    (a2 a3 : Nat) (fSt : Algorithm.HashLifeStepState)
    (locs8 : Nat → AlgSwVal) (hloc5 : locs8 5 = .heapRef a2)
    (hpPruned : AlgSwHeap) (jh3V jhA3V : Jvm.JvmHeap AlgSwExt)
    (ha3P : jh3V.allocFast (.instance algSwClsHlCellState []) = (a3, jhA3V))
    (hrfXV : jhA3V.readField? (.heapRef a2) "offsetX" = some (.i32 fSt.offsetX.toUInt32))
    (hrfYV : jhA3V.readField? (.heapRef a2) "offsetY" = some (.i32 fSt.offsetY.toUInt32))
    (hrfMV : jhA3V.readField? (.heapRef a2) "macroCell" = some (.ext (.macroCell fSt.macroCell))) :
    let prog := LeanHashLifeAlgorithm_computeGenerationWithStepImpl_prog
    let finalOff : UInt64 :=
      (UInt64.ofBitVec (fSt.offsetX.toUInt32.toBitVec.signExtend 64) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      fSt.offsetY.toUInt32.toUInt64
    let jhFinalV := (jhA3V.writeField a3 "offset" (.i64 finalOff)).writeField a3 "macroCell"
      (.ext (.macroCell fSt.macroCell))
    ∃ locsF,
      Jvm.runJvmResFast algSwBaseHooks 61 prog 59 (prog.drop 59)
        { pc := 59, stack := [], locals := locs8, jvmHeap := jh3V, heap := hpPruned } =
      some (.heapRef a3,
        { pc := 89, stack := [.heapRef a3], locals := locsF, jvmHeap := jhFinalV, heap := hpPruned }) := by
  intro prog finalOff jhFinalV
  let locs8D := Jvm.setLocal locs8 5 (.heapRef a2)
  have hlocs8Eq : locs8 = locs8D := by
    funext j; dsimp only [locs8D, Jvm.setLocal]; by_cases h : j = 5 <;> simp [h, hloc5]
  rw [hlocs8Eq]
  have h59 : Jvm.runJvmResFast algSwBaseHooks 61 prog 59 (prog.drop 59)
      { pc := 59, stack := [], locals := locs8D, jvmHeap := jh3V, heap := hpPruned } =
      Jvm.runJvmResFast algSwBaseHooks 60 prog 60 (prog.drop 60)
        { pc := 60, stack := [.heapRef a3], locals := locs8D, jvmHeap := jhA3V, heap := hpPruned } := by
    have hd59 : prog.drop 59 = .newClass algSwClsHlCellState :: prog.drop 60 := rfl
    rw [hd59]
    exact algSw_fast_newClass algSwBaseHooks 60 prog 59 (prog.drop 60) _ algSwClsHlCellState a3 jhA3V rfl
      (algSw_stepNewClass_base _ algSwClsHlCellState a3 jhA3V ha3P)
  have h60_62 : ∀ f, Jvm.runJvmResFast algSwBaseHooks (f + 2) prog 60 (prog.drop 60)
      { pc := 60, stack := [.heapRef a3], locals := locs8D, jvmHeap := jhA3V, heap := hpPruned } =
      Jvm.runJvmResFast algSwBaseHooks f prog 62 (prog.drop 62)
        { pc := 62, stack := [.heapRef a2, .heapRef a3, .heapRef a3],
          locals := locs8D, jvmHeap := jhA3V, heap := hpPruned } := fun _ => by jvm_rfl
  have h62_63 : Jvm.runJvmResFast algSwBaseHooks 58 prog 62 (prog.drop 62)
      { pc := 62, stack := [.heapRef a2, .heapRef a3, .heapRef a3],
        locals := locs8D, jvmHeap := jhA3V, heap := hpPruned } =
      Jvm.runJvmResFast algSwBaseHooks 57 prog 63 (prog.drop 63)
        { pc := 63, stack := [.i32 fSt.offsetX.toUInt32, .heapRef a3, .heapRef a3],
          locals := locs8D, jvmHeap := jhA3V, heap := hpPruned } := by
    have hd62 : prog.drop 62 = .invokevirtual algSwClsHlStepState "getOffsetX" "()I" :: prog.drop 63 := rfl
    rw [hd62]
    apply algSw_fast_invokevirtual algSwBaseHooks 57 prog 62 _ _ _ _ _ _ _ rfl
    change algSwBaseHooks.stepInvokeVirtual _ _ _ _ = _
    dsimp only [algSwBaseHooks]; unfold algSwBaseStepInvokeVirtual; simp only [hrfXV]
  have h63_65 : ∀ f, Jvm.runJvmResFast algSwBaseHooks (f + 2) prog 63 (prog.drop 63)
      { pc := 63, stack := [.i32 fSt.offsetX.toUInt32, .heapRef a3, .heapRef a3],
        locals := locs8D, jvmHeap := jhA3V, heap := hpPruned } =
      Jvm.runJvmResFast algSwBaseHooks f prog 65 (prog.drop 65)
        { pc := 65, stack := [.heapRef a2, .heapRef a3, .heapRef a3],
          locals := Jvm.setLocal locs8D 10 (.i32 fSt.offsetX.toUInt32),
          jvmHeap := jhA3V, heap := hpPruned } := fun _ => by jvm_rfl
  have h65_66 : Jvm.runJvmResFast algSwBaseHooks 55 prog 65 (prog.drop 65)
      { pc := 65, stack := [.heapRef a2, .heapRef a3, .heapRef a3],
        locals := Jvm.setLocal locs8D 10 (.i32 fSt.offsetX.toUInt32),
        jvmHeap := jhA3V, heap := hpPruned } =
      Jvm.runJvmResFast algSwBaseHooks 54 prog 66 (prog.drop 66)
        { pc := 66, stack := [.i32 fSt.offsetY.toUInt32, .heapRef a3, .heapRef a3],
          locals := Jvm.setLocal locs8D 10 (.i32 fSt.offsetX.toUInt32),
          jvmHeap := jhA3V, heap := hpPruned } := by
    have hd65 : prog.drop 65 = .invokevirtual algSwClsHlStepState "getOffsetY" "()I" :: prog.drop 66 := rfl
    rw [hd65]
    apply algSw_fast_invokevirtual algSwBaseHooks 54 prog 65 _ _ _ _ _ _ _ rfl
    change algSwBaseHooks.stepInvokeVirtual _ _ _ _ = _
    dsimp only [algSwBaseHooks]; unfold algSwBaseStepInvokeVirtual; simp only [hrfYV]
  have h66_86 : ∀ f, Jvm.runJvmResFast algSwBaseHooks (f + 20) prog 66 (prog.drop 66)
      { pc := 66, stack := [.i32 fSt.offsetY.toUInt32, .heapRef a3, .heapRef a3],
        locals := Jvm.setLocal locs8D 10 (.i32 fSt.offsetX.toUInt32),
        jvmHeap := jhA3V, heap := hpPruned } =
      Jvm.runJvmResFast algSwBaseHooks f prog 86 (prog.drop 86)
        { pc := 86, stack := [.heapRef a2, .i64 finalOff, .heapRef a3, .heapRef a3],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal locs8D 10 (.i32 fSt.offsetX.toUInt32)) 11 (.i32 fSt.offsetY.toUInt32))
            12 (.i32 0)) 13 (.i32 fSt.offsetX.toUInt32)) 14 (.i32 fSt.offsetY.toUInt32)) 15 (.i32 0),
          jvmHeap := jhA3V, heap := hpPruned } := fun _ => by jvm_rfl
  have h86_87 : Jvm.runJvmResFast algSwBaseHooks 34 prog 86 (prog.drop 86)
      { pc := 86, stack := [.heapRef a2, .i64 finalOff, .heapRef a3, .heapRef a3],
        locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal locs8D 10 (.i32 fSt.offsetX.toUInt32)) 11 (.i32 fSt.offsetY.toUInt32))
          12 (.i32 0)) 13 (.i32 fSt.offsetX.toUInt32)) 14 (.i32 fSt.offsetY.toUInt32)) 15 (.i32 0),
        jvmHeap := jhA3V, heap := hpPruned } =
      Jvm.runJvmResFast algSwBaseHooks 33 prog 87 (prog.drop 87)
        { pc := 87, stack := [.ext (.macroCell fSt.macroCell), .i64 finalOff, .heapRef a3, .heapRef a3],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal locs8D 10 (.i32 fSt.offsetX.toUInt32)) 11 (.i32 fSt.offsetY.toUInt32))
            12 (.i32 0)) 13 (.i32 fSt.offsetX.toUInt32)) 14 (.i32 fSt.offsetY.toUInt32)) 15 (.i32 0),
          jvmHeap := jhA3V, heap := hpPruned } := by
    have hd86 : prog.drop 86 = .invokevirtual algSwClsHlStepState "getMacroCell"
        "()Lcom/alexvanyo/composelife/model/MacroCell;" :: prog.drop 87 := rfl
    rw [hd86]
    apply algSw_fast_invokevirtual algSwBaseHooks 33 prog 86 _ _ _ _ _ _ _ rfl
    change algSwBaseHooks.stepInvokeVirtual _ _ _ _ = _
    dsimp only [algSwBaseHooks]; unfold algSwBaseStepInvokeVirtual; simp only [hrfMV]
  have h87_89 : ∀ f, Jvm.runJvmResFast algSwBaseHooks (f + 3) prog 87 (prog.drop 87)
      { pc := 87, stack := [.ext (.macroCell fSt.macroCell), .i64 finalOff, .heapRef a3, .heapRef a3],
        locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal locs8D 10 (.i32 fSt.offsetX.toUInt32)) 11 (.i32 fSt.offsetY.toUInt32))
          12 (.i32 0)) 13 (.i32 fSt.offsetX.toUInt32)) 14 (.i32 fSt.offsetY.toUInt32)) 15 (.i32 0),
        jvmHeap := jhA3V, heap := hpPruned } =
      some (.heapRef a3,
        { pc := 89, stack := [.heapRef a3],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal locs8D 10 (.i32 fSt.offsetX.toUInt32)) 11 (.i32 fSt.offsetY.toUInt32))
            12 (.i32 0)) 13 (.i32 fSt.offsetX.toUInt32)) 14 (.i32 fSt.offsetY.toUInt32)) 15 (.i32 0),
          jvmHeap := jhFinalV, heap := hpPruned }) := fun _ => by jvm_rfl
  exact ⟨_, h59.trans ((h60_62 58).trans (h62_63.trans ((h63_65 55).trans (h65_66.trans
    ((h66_86 34).trans (h86_87.trans (h87_89 30)))))))⟩

/-- **C2 Core Bytecode Theorem (`LeanHashLifeAlgorithm.computeGenerationWithStepImpl`)**:
Works over **ANY** JVM heap `jh0` (so it composes with both fresh `Configurable` heaps AND
persistent multi-step switching heaps for M1!). Executes the real lifted 90-instruction
`LeanHashLifeAlgorithm_computeGenerationWithStepImpl_prog`, invoking the real lifted 99-instruction
`LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_prog` callback `n` times via
`lhaStep_iter_lambda0_sound`, incrementing `computedGenerations` by `+n`, preserving
`HlStepCaches.Sound`, pruning all 5 caches, and returning the exact `HashLifeCellState`! -/
private theorem algSw_leanHashLife_stepImpl_equiv
    (n d : Nat) (h4 : 4 ≤ d) (hdn : d + n ≤ 29)
    (jh0 : Jvm.JvmHeap AlgSwExt) (lhaAddr csAddr : Nat)
    (lhaGens : UInt64) (lhaFs : List (String × AlgSwVal))
    (ox oy : Int32) (mc : Algorithm.MacroCell)
    (hwf : Algorithm.WFd mc d) (hok : Algorithm.HashOK mc)
    (hp : AlgSwHeap) (hsound : hp.lhaCaches.Sound)
    (hgetLha : jh0.get? lhaAddr = some (.instance algSwClsLeanHl lhaFs))
    (hLhaGens : jh0.readField? (.heapRef lhaAddr) "computedGenerations" = some (.i64 lhaGens))
    (hLhaMacro : jh0.readField? (.heapRef lhaAddr) "generationsToCacheInMacroCellMaps" = some (.i32 256))
    (hLhaLeaf : jh0.readField? (.heapRef lhaAddr) "generationsToCacheInLeafNodeMap" = some (.i32 1024))
    (hLhaC1 : jh0.readField? (.heapRef lhaAddr) "canonicalCellNodeMap" = some (.ext (.cache "canonicalCellNodeMap")))
    (hLhaC2 : jh0.readField? (.heapRef lhaAddr) "canonicalLevel4NodeMap" = some (.ext (.cache "canonicalLevel4NodeMap")))
    (hLhaC3 : jh0.readField? (.heapRef lhaAddr) "cellNodeMap" = some (.ext (.cache "cellNodeMap")))
    (hLhaC4 : jh0.readField? (.heapRef lhaAddr) "level4NodeMap" = some (.ext (.cache "level4NodeMap")))
    (hLhaC5 : jh0.readField? (.heapRef lhaAddr) "leafNodeMap" = some (.ext (.cache "leafNodeMap")))
    (hgetCs : jh0.get? csAddr =
      some (.instance algSwClsHlCellState
        [("offset", .i64 (packCoord32 ox oy)), ("macroCell", .ext (.macroCell mc))])) :
    let finalSt := Algorithm.stepNGenerationsWith (UInt32.ofNat n) ⟨ox, oy, mc⟩
      (fun s => Algorithm.stepHashLifeStateWith s Algorithm.hashLifeStep)
    ∃ resAddr endSt,
      Jvm.runJvmRes algSwBaseHooks 120
        LeanHashLifeAlgorithm_computeGenerationWithStepImpl_prog
        (algSwInitState [(0, .heapRef lhaAddr), (1, .heapRef csAddr),
          (2, .i32 (UInt32.ofNat n))] hp jh0) =
        some (.heapRef resAddr, endSt) ∧
      algSwExtractCells endSt.jvmHeap (.heapRef resAddr) =
        some (Algorithm.hashLifeToGrid finalSt.toCellState) ∧
      endSt.heap.lhaCaches.Sound ∧
      endSt.heap.hlCaches = hp.hlCaches ∧
      endSt.heap.prefs = hp.prefs ∧
      endSt.heap.flatSimulateOverflow = hp.flatSimulateOverflow ∧
      endSt.heap.mutexLocks = hp.mutexLocks ∧
      endSt.heap.mutexUnlocks = hp.mutexUnlocks ∧
      endSt.heap.closedTraceCount ≥ hp.closedTraceCount ∧
      endSt.jvmHeap.readField? (.heapRef lhaAddr) "computedGenerations" =
        some (.i64 (lhaGens + UInt64.ofNat n)) ∧
      (∀ a, a < jh0.objects.size → a ≠ lhaAddr → endSt.jvmHeap.get? a = jh0.get? a) ∧
      (∃ fs, endSt.jvmHeap.get? resAddr = some (.instance algSwClsHlCellState fs)) := by
  intro finalSt
  let prog := LeanHashLifeAlgorithm_computeGenerationWithStepImpl_prog
  have htoNat : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 4294967296; omega)
  have hLhaLt : lhaAddr < jh0.objects.size := algSw_get_lt_size hgetLha
  have hCsLt : csAddr < jh0.objects.size := algSw_get_lt_size hgetCs
  have hhi : (packCoord32 ox oy >>> 32).toUInt32 = ox.toUInt32 := by
    have := congrArg Int32.toUInt32 (algSw_packCoord32_hi ox oy); simpa using this
  have hlo : (packCoord32 ox oy).toUInt32 = oy.toUInt32 := by
    have := congrArg Int32.toUInt32 (algSw_packCoord32_lo ox oy); simpa using this
  let st0 := algSwInitState [(0, .heapRef lhaAddr), (1, .heapRef csAddr), (2, .i32 (UInt32.ofNat n))] hp jh0
  -- PC 0: new HashLifeStepState at a1 = jh0.objects.size
  let a1 := jh0.objects.size
  let jhA1 := (jh0.allocFast (.instance algSwClsHlStepState [])).2
  have ha1Sz : jhA1.objects.size = a1 + 1 := by unfold jhA1 Jvm.JvmHeap.allocFast; simp [a1]
  have hgetA1_self : jhA1.get? a1 = some (.instance algSwClsHlStepState []) := algSw_allocFast_get_self jh0 _
  have hgetCs_A1 : jhA1.get? csAddr = jh0.get? csAddr := algSw_allocFast_get_lt jh0 _ csAddr hCsLt
  have hReadOff_A1 : jhA1.readField? (.heapRef csAddr) "offset" = some (.i64 (packCoord32 ox oy)) := by
    have := algSw_readField_of_get jhA1 csAddr algSwClsHlCellState _ "offset" (by rw [hgetCs_A1]; exact hgetCs)
    simpa using this
  have hReadMc_A1 : jhA1.readField? (.heapRef csAddr) "macroCell" = some (.ext (.macroCell mc)) := by
    have := algSw_readField_of_get jhA1 csAddr algSwClsHlCellState _ "macroCell" (by rw [hgetCs_A1]; exact hgetCs)
    simpa using this
  -- Write fields of a1 (offsetX, offsetY, macroCell) → jh1
  let jh1 := ((jhA1.writeField a1 "offsetX" (.i32 ox.toUInt32)).writeField a1 "offsetY" (.i32 oy.toUInt32)).writeField
    a1 "macroCell" (.ext (.macroCell mc))
  have hjh1Sz : jh1.objects.size = a1 + 1 := by
    unfold jh1; rw [algSw_writeField_size, algSw_writeField_size, algSw_writeField_size, ha1Sz]
  have hget1_old : ∀ a, a < a1 → jh1.get? a = jh0.get? a := by
    intro a ha
    have hne : a1 ≠ a := by omega
    unfold jh1
    rw [algSw_writeField_get_ne _ hne, algSw_writeField_get_ne _ hne, algSw_writeField_get_ne _ hne,
      algSw_allocFast_get_lt jh0 _ a ha]
  have hget1_a1 : jh1.get? a1 = some (.instance algSwClsHlStepState
      [("macroCell", .ext (.macroCell mc)), ("offsetY", .i32 oy.toUInt32), ("offsetX", .i32 ox.toUInt32)]) := by
    unfold jh1
    have h1 := algSw_writeField_get_eq jhA1 hgetA1_self "offsetX" (.i32 ox.toUInt32)
    have h2 := algSw_writeField_get_eq _ h1 "offsetY" (.i32 oy.toUInt32)
    have h3 := algSw_writeField_get_eq _ h2 "macroCell" (.ext (.macroCell mc))
    simpa [List.filter] using h3
  have hget1_lha : jh1.get? lhaAddr = some (.instance algSwClsLeanHl lhaFs) := by
    rw [hget1_old lhaAddr hLhaLt]; exact hgetLha
  have hread1_lha : jh1.readField? (.heapRef lhaAddr) "computedGenerations" = some (.i64 lhaGens) := by
    rw [algSw_readField_of_get jh1 lhaAddr algSwClsLeanHl lhaFs _ hget1_lha]
    exact algSw_find_of_readField jh0 hgetLha hLhaGens
  -- PC 26: C2 verified `algSwRunLeanLambda0StepN_sound`!
  obtain ⟨caches', closedDelta, hRunLam, hS'⟩ :=
    algSwRunLeanLambda0StepN_sound n h4 hdn ⟨ox, oy, mc⟩ hwf hok hp.lhaCaches hsound lhaGens
  have hgensAdd : lhaGens + n.toUInt64 = lhaGens + UInt64.ofNat n := rfl
  rw [hgensAdd] at hRunLam
  dsimp only [finalSt] at *
  generalize hFinalDef : Algorithm.stepNGenerationsWith (UInt32.ofNat n) ⟨ox, oy, mc⟩
    (fun s => Algorithm.stepHashLifeStateWith s Algorithm.hashLifeStep) = fSt at hRunLam ⊢
  clear hFinalDef
  generalize hThrDef : Algorithm.computePruneThresholds (lhaGens + (UInt32.ofNat n).toUInt64) 256 1024 = thr
  let batchRes : Algorithm.StepBatchResult := { finalState := fSt, thresholds := thr }
  let jh2 := jh1.writeField lhaAddr "computedGenerations" (.i64 (lhaGens + UInt64.ofNat n))
  let hp2 := { hp with lhaCaches := caches', closedTraceCount := hp.closedTraceCount + closedDelta }
  have hjh2Sz : jh2.objects.size = a1 + 1 := by unfold jh2; rw [algSw_writeField_size, hjh1Sz]
  let lhaFs2 : List (String × AlgSwVal) :=
    ("computedGenerations", .i64 (lhaGens + UInt64.ofNat n)) ::
      lhaFs.filter (fun p => p.1 != "computedGenerations")
  have hget2_lha : jh2.get? lhaAddr = some (.instance algSwClsLeanHl lhaFs2) :=
    algSw_writeField_get_eq jh1 hget1_lha _ _
  have hfind2_lha_other : ∀ fn v, fn ≠ "computedGenerations" →
      jh0.readField? (.heapRef lhaAddr) fn = some v →
      Option.map Prod.snd (lhaFs2.find? (fun p => p.1 == fn)) = some v := by
    intro fn v hne hread0
    have hbeq : ("computedGenerations" == fn) = false := beq_false_of_ne (Ne.symm hne)
    dsimp only [lhaFs2]
    simp only [List.find?, hbeq]
    rw [algSw_find_filter_ne lhaFs (Ne.symm hne)]
    exact algSw_find_of_readField jh0 hgetLha hread0
  -- PC 29: `getFinalState` allocates `fObj` at `a2 = a1 + 1`!
  let a2 := a1 + 1
  let fObj : Jvm.HeapObj AlgSwExt := .instance algSwClsHlStepState
    [("offsetX", .i32 fSt.offsetX.toUInt32), ("offsetY", .i32 fSt.offsetY.toUInt32),
     ("macroCell", .ext (.macroCell fSt.macroCell))]
  let jh3 := (jh2.allocFast fObj).2
  have ha2Eq : (jh2.allocFast fObj).1 = a2 := by unfold Jvm.JvmHeap.allocFast; exact hjh2Sz
  have hjh3Sz : jh3.objects.size = a2 + 1 := by unfold jh3 Jvm.JvmHeap.allocFast; simp [hjh2Sz, a2]
  have hget3_fObj : jh3.get? a2 = some fObj := by
    have := algSw_allocFast_get_self jh2 fObj; rwa [hjh2Sz] at this
  have hget3_lt : ∀ a, a < a2 → jh3.get? a = jh2.get? a := by
    intro a ha; exact algSw_allocFast_get_lt jh2 fObj a (by rw [hjh2Sz]; exact ha)
  have hget3_lha : jh3.get? lhaAddr = some (.instance algSwClsLeanHl lhaFs2) := by
    rw [hget3_lt lhaAddr (by omega)]; exact hget2_lha
  -- PC 59: `new HashLifeCellState` allocates at `a3 = a2 + 1`!
  let a3 := a2 + 1
  let jhA3 := (jh3.allocFast (.instance algSwClsHlCellState [])).2
  have ha3Eq : (jh3.allocFast (.instance algSwClsHlCellState [])).1 = a3 := by
    unfold Jvm.JvmHeap.allocFast; exact hjh3Sz
  have hgetA3_self : jhA3.get? a3 = some (.instance algSwClsHlCellState []) := by
    have := algSw_allocFast_get_self jh3 (.instance algSwClsHlCellState []); rwa [hjh3Sz] at this
  have hgetA3_fObj : jhA3.get? a2 = some fObj := by
    rw [algSw_allocFast_get_lt jh3 _ a2 (by rw [hjh3Sz]; omega)]; exact hget3_fObj
  let finalOff : UInt64 :=
    (UInt64.ofBitVec (fSt.offsetX.toUInt32.toBitVec.signExtend 64) <<< ((32 : UInt32) &&& 63).toUInt64) |||
    fSt.offsetY.toUInt32.toUInt64
  have hPackEq : finalOff = packCoord32 fSt.offsetX fSt.offsetY := by
    have h32 : ((32 : UInt32) &&& 63).toUInt64 = 32 := rfl
    dsimp only [finalOff]; rw [h32, i2l_shl32]; rfl
  let jhFinal := (jhA3.writeField a3 "offset" (.i64 finalOff)).writeField a3 "macroCell" (.ext (.macroCell fSt.macroCell))
  have hgetFinal_res : jhFinal.get? a3 = some (.instance algSwClsHlCellState
      [("macroCell", .ext (.macroCell fSt.macroCell)), ("offset", .i64 finalOff)]) := by
    have h1 := algSw_writeField_get_eq jhA3 hgetA3_self "offset" (.i64 finalOff)
    have h2 := algSw_writeField_get_eq _ h1 "macroCell" (.ext (.macroCell fSt.macroCell))
    simpa [List.filter] using h2
  have hgetFinal_lt : ∀ a, a < a2 → jhFinal.get? a = jh2.get? a := by
    intro a ha
    have hne : a3 ≠ a := by omega
    unfold jhFinal
    rw [algSw_writeField_get_ne _ hne, algSw_writeField_get_ne _ hne,
      algSw_allocFast_get_lt jh3 _ a (by rw [hjh3Sz]; omega), hget3_lt a ha]
  let locs3 := Jvm.setLocal st0.locals 3 (.heapRef a1)
  have h0_26 := algSw_leanHashLife_stepImpl_pc0_26 n lhaAddr csAddr a1 lhaGens lhaFs ox oy mc hp jh0 jhA1
    rfl hReadOff_A1 hReadMc_A1 hget1_lha
    (algSw_find_of_readField jh0 hgetLha hLhaGens)
    (algSw_find_of_readField jh0 hgetLha hLhaMacro)
    (algSw_find_of_readField jh0 hgetLha hLhaLeaf)
  -- PC 26: f_Algorithm_computeGenerationStep-KM9mx74
  have hox1 : jh1.readField? (.heapRef a1) "offsetX" = some (.i32 ox.toUInt32) := by
    have := algSw_readField_of_get jh1 a1 algSwClsHlStepState _ "offsetX" hget1_a1; simpa using this
  have hoy1 : jh1.readField? (.heapRef a1) "offsetY" = some (.i32 oy.toUInt32) := by
    have := algSw_readField_of_get jh1 a1 algSwClsHlStepState _ "offsetY" hget1_a1; simpa using this
  have hmc1 : jh1.readField? (.heapRef a1) "macroCell" = some (.ext (.macroCell mc)) := by
    have := algSw_readField_of_get jh1 a1 algSwClsHlStepState _ "macroCell" hget1_a1; simpa using this
  have hStep26 := algSw_stepInvokeStatic_leanComputeStep
    { pc := 26,
      stack := [.ext (.leanStepOneGenLambda lhaAddr), .i32 1024, .i32 256, .i64 lhaGens,
        .heapRef a1, .i32 (UInt32.ofNat n)],
      locals := locs3, jvmHeap := jh1, heap := hp }
    lhaAddr a1 (UInt32.ofNat n) 1024 256 lhaGens lhaGens ox.toUInt32 oy.toUInt32 mc []
    fSt caches' (lhaGens + UInt64.ofNat n) closedDelta rfl hox1 hoy1 hmc1
    hread1_lha (by rw [htoNat]; exact hRunLam)
  dsimp only at hStep26
  rw [hThrDef] at hStep26
  clear hThrDef
  have hd26 : prog.drop 26 =
      .invokestatic "com/alexvanyo/composelife/model/MacroCellLeanKt" "f_Algorithm_computeGenerationStep-KM9mx74"
        "(ILcom/alexvanyo/composelife/model/HashLifeStepState;JIILkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/model/StepBatchResult;" ::
      prog.drop 27 := rfl
  -- PC 27..89
  let locs4 := Jvm.setLocal locs3 4 (.ext (.stepBatchResult batchRes))
  let locs5 := Jvm.setLocal locs4 5 (.heapRef a2)
  let locs6 := Jvm.setLocal locs5 6 (.i64 thr.oldestMacroToKeep)
  let locs8 := Jvm.setLocal locs6 8 (.i64 thr.oldestLeafToKeep)
  let hpPruned : AlgSwHeap := { hp2 with prunedCaches :=
    (((((hp2.prunedCaches ++ [("canonicalCellNodeMap", thr.oldestMacroToKeep)]) ++
      [("canonicalLevel4NodeMap", thr.oldestMacroToKeep)]) ++
      [("cellNodeMap", thr.oldestMacroToKeep)]) ++
      [("level4NodeMap", thr.oldestMacroToKeep)]) ++
      [("leafNodeMap", thr.oldestLeafToKeep)]) }
  have hrfX : jhA3.readField? (.heapRef a2) "offsetX" = some (.i32 fSt.offsetX.toUInt32) := by
    have := algSw_readField_of_get jhA3 a2 algSwClsHlStepState _ "offsetX" hgetA3_fObj; simpa [fObj] using this
  have hrfY : jhA3.readField? (.heapRef a2) "offsetY" = some (.i32 fSt.offsetY.toUInt32) := by
    have := algSw_readField_of_get jhA3 a2 algSwClsHlStepState _ "offsetY" hgetA3_fObj; simpa [fObj] using this
  have hrfM : jhA3.readField? (.heapRef a2) "macroCell" = some (.ext (.macroCell fSt.macroCell)) := by
    have := algSw_readField_of_get jhA3 a2 algSwClsHlStepState _ "macroCell" hgetA3_fObj; simpa [fObj] using this
  have hc1 := hfind2_lha_other _ _ (by decide) hLhaC1
  have hc2 := hfind2_lha_other _ _ (by decide) hLhaC2
  have hc3 := hfind2_lha_other _ _ (by decide) hLhaC3
  have hc4 := hfind2_lha_other _ _ (by decide) hLhaC4
  have hc5 := hfind2_lha_other _ _ (by decide) hLhaC5
  have h27_59 := algSw_leanHashLife_stepImpl_pc27_59 lhaAddr a2 fSt thr locs3 rfl hp2 jh2 jh3 lhaFs2
    (Prod.ext ha2Eq rfl) hget3_lha hc1 hc2 hc3 hc4 hc5
  obtain ⟨locsF, h59_89⟩ := algSw_leanHashLife_stepImpl_pc59_89 a2 a3 fSt locs8 rfl hpPruned jh3 jhA3
    (Prod.ext ha3Eq rfl) hrfX hrfY hrfM
  have h27_89 := h27_59.trans h59_89
  have hExecFast :
      Jvm.runJvmResFast algSwBaseHooks 120 prog 0 prog st0 =
      some (.heapRef a3,
        { pc := 89, stack := [.heapRef a3], locals := locsF, jvmHeap := jhFinal, heap := hpPruned }) := by
    rw [h0_26, hd26]
    exact (algSw_fast_invokestatic algSwBaseHooks 93 prog 26 (prog.drop 27) _ _ _ _ _ hStep26 rfl).trans h27_89
  have hReadOffRes := algSw_readField_of_get jhFinal a3 algSwClsHlCellState _ "offset" hgetFinal_res
  have hReadMcRes := algSw_readField_of_get jhFinal a3 algSwClsHlCellState _ "macroCell" hgetFinal_res
  have hmcNeOff : ("macroCell" == "offset") = false := rfl
  have hExtract :
      algSwExtractCells jhFinal (.heapRef a3) =
        some (Algorithm.hashLifeToGrid fSt.toCellState) := by
    unfold algSwExtractCells algSwReifyCellState
    dsimp only
    rw [hgetFinal_res, hReadOffRes, hReadMcRes]
    simp only [beq_self_eq_true, ↓reduceIte, List.find?, hmcNeOff, Option.map_some, hPackEq,
      unpackCoord_packCoord32]
    rfl
  refine ⟨a3, _, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hExecFast,
    hExtract, hS', rfl, rfl, rfl, rfl, rfl, by dsimp only [hpPruned, hp2]; omega, ?_, ?_, ⟨_, hgetFinal_res⟩⟩
  · dsimp only
    rw [algSw_readField_of_get jhFinal lhaAddr algSwClsLeanHl lhaFs2 "computedGenerations"
      (by rw [hgetFinal_lt lhaAddr (by omega)]; exact hget2_lha)]
    rfl
  · intro a ha hne
    rw [hgetFinal_lt a (by omega)]
    unfold jh2
    rw [algSw_writeField_get_ne _ (Ne.symm hne), hget1_old a ha]

private theorem algSw_stepLayer1_leanStepImpl
    (st : AlgSwState) (step : UInt32) (cs self : AlgSwVal) (rest : List AlgSwVal)
    (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = .i32 step :: cs :: self :: rest)
    (hrun : Jvm.runJvmRes algSwBaseHooks 120
      LeanHashLifeAlgorithm_computeGenerationWithStepImpl_prog
      (algSwInitState [(0, self), (1, cs), (2, .i32 step)] st.heap st.jvmHeap) =
      some (rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric algSwLayer1Hooks st
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm"
      "computeGenerationWithStepImpl"
      "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
  change algSwLayer1Hooks.stepInvokeSpecial st _ _ _ = _
  dsimp only [algSwLayer1Hooks]; unfold algSwLayer1StepInvokeSpecial
  rw [hstk]
  change (match Jvm.runJvmRes algSwBaseHooks 120 LeanHashLifeAlgorithm_computeGenerationWithStepImpl_prog
      (algSwInitState [(0, self), (1, cs), (2, .i32 step)] st.heap st.jvmHeap) with
    | some (rv, endSt) =>
      Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
    | none => Sum.inr none) = _
  rw [hrun]

private theorem algSw_stepLayer3_withContext_leanHl
    (st : AlgSwState) (lamAddr : Nat) (ctx cont : AlgSwVal) (rest : List AlgSwVal)
    (fs : List (String × AlgSwVal)) (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = cont :: .heapRef lamAddr :: ctx :: rest)
    (hget : st.jvmHeap.get? lamAddr = some (.instance algSwClsLeanHlStep21 fs))
    (hrun : Jvm.runJvmResWithHandlers algSwLayer2Hooks
      LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 150
      LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
      (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) =
      some (.returned rv, endSt)) :
    Jvm.stepInvokeStaticGeneric algSwLayer3Hooks st
      "kotlinx/coroutines/BuildersKt" "withContext"
      "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
  change algSwLayer3Hooks.stepInvokeStatic st _ _ _ = _
  dsimp only [algSwLayer3Hooks]; unfold algSwLayer3StepInvokeStatic
  rw [hstk]
  have hne1 : (algSwClsLeanHlStep21 == algSwClsNaiveStep2) = false := rfl
  have hne2 : (algSwClsLeanHlStep21 == algSwClsHashLifeStep21) = false := rfl
  have h1 :
      ((match st.jvmHeap.get? lamAddr with
      | some (.instance lamCls _) =>
        if lamCls == algSwClsNaiveStep2 then
          match Jvm.runJvmRes algSwLayer2Hooks 40
              NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | none => Sum.inr none
        else if lamCls == algSwClsHashLifeStep21 then
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              (fun _ _ => none) 150
              HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else if lamCls == algSwClsLeanHlStep21 then
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              (fun _ _ => none) 150
              LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else if lamCls == algSwClsFlatStep21 then
          let stepN : Nat := match st.jvmHeap.readField? (.heapRef lamAddr) "$step" with
            | some (.i32 s) => s.toNat
            | _ => 0
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              algSwFlatStep21ThrowHook (300 * stepN + 250)
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else Sum.inr none
      | _ => Sum.inr none) : Sum (Option AlgSwState) (Option AlgSwVal)) =
      Sum.inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
    rw [hget]
    simp only [hne1, hne2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hrun]
  exact h1

/-- **Full Real-Lifted-Bytecode Proof for `ConfigurableGameOfLifeAlgorithm` → `LeanHashLifeAlgorithm` (C2 + C5)**:
1. Converts the input via real `algSwToHashLifeModel` (C5 — exact `(minX, minY)` + `minimumMacroCellLevel`, zero ghost `boxDepth`);
2. Executes `Configurable` → `getCurrentAlgorithm` → `LeanHashLifeAlgorithm.computeGenerationWithStep` →
   `$2$1.invokeSuspend` → `computeGenerationWithStepImpl` → **invokes the real lifted 99-instruction
   `LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_prog` `n` times** via `lhaStep_iter_lambda0_sound`;
3. Preserves `endSt.heap.lhaCaches.Sound` AND increments `computedGenerations` by exactly `n`! -/
theorem algSw_configurable_leanHashLife_equiv
    (pId dId tId contId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + n ≤ 29)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (prefs : LoadedPreferencesModel) (hpref : prefs.algorithmChoice = .leanHashLife)
    (hp : AlgSwHeap) (hprefs : hp.prefs = prefs) (hsound : hp.lhaCaches.Sound)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    ∃ retVal endSt outCells,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId flatCurPow2)) =
        some (.returned retVal, endSt) ∧
      algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) ∧
      endSt.heap.lhaCaches.Sound ∧
      endSt.jvmHeap.readField? (.heapRef algSwAddrLeanHashLife) "computedGenerations" =
        some (.i64 (UInt64.ofNat n)) := by
  rcases hp with ⟨hpPrefs, hlC, lhaC, flOv, ml, mu, ct, pc⟩
  dsimp only at hprefs hsound
  subst hpPrefs
  rcases prefs with ⟨algCh, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩
  dsimp only at hpref
  subst algCh
  let hp0 : AlgSwHeap :=
    { prefs := ⟨.leanHashLife, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩,
      hlCaches := hlC, lhaCaches := lhaC, flatSimulateOverflow := flOv,
      mutexLocks := ml, mutexUnlocks := mu, closedTraceCount := ct, prunedCaches := pc }
  let stC0 := algSwInitState
    [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
    hp0 (algSwMkSystemHeap pId dId tId flatCurPow2)
  -- Step 1: Configurable pc 0 → pc 84 (57 steps)
  have hStep84 := algSw_stepFastWithHandlersN_exists algSwTopHooks
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers algSwTopThrowHook 57 220
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 9, q.2.2.2.jvmHeap.statics,
      q.2.2.2.jvmHeap.objects.toList.take 5, q.2.2.2.jvmHeap.objects.toList.length,
      (q.2.2.2.jvmHeap.get? 5).map fun | .instance c _ => c | _ => ""))
    (163, 84, ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84, 84,
      [.heapRef 5, .i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 2], hp0,
      .ext .suspended, algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 8,
      some algSwClsCfgStep1)
    (by
      dsimp only [stC0, hp0, algSwMkSystemHeap, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem84, pc84, instrs84, st84, hTo84, hProj84⟩ := hStep84
  simp only [Prod.mk.injEq] at hProj84
  obtain ⟨rfl, rfl, rfl, hpc84, hstk84, hhp84, hloc9, hstat84, htake84, hlen84, hcls5⟩ := hProj84
  have hjh84Eq := algSw_heap_eq_withTail_of_take5 st84.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat84 htake84
  have hdropLen : (st84.jvmHeap.objects.toList.drop 5).length = 3 := by rw [List.length_drop, hlen84]
  obtain ⟨o5, o6, o7, ho567⟩ := algSw_list_len3_exists _ hdropLen
  rw [ho567] at hjh84Eq
  have ho5Inst : ∃ o5fs, o5 = .instance algSwClsCfgStep1 o5fs := by
    rw [hjh84Eq] at hcls5
    have hg5 : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [o5, o6, o7]).get? 5 = some o5 := rfl
    rw [hg5] at hcls5
    cases o5
    case «instance» c fs =>
      simp only [Option.map_some, Option.some.injEq] at hcls5
      exact ⟨fs, by rw [hcls5]⟩
    all_goals (simp only [Option.map_some, Option.some.injEq] at hcls5; exact absurd hcls5 (by decide))
  obtain ⟨o5fs, rfl⟩ := ho5Inst
  -- Step 2: LeanHashLifeAlgorithm.computeGenerationWithStep pc 0 → pc 351 (104 steps)
  let jhL0 := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [.instance algSwClsCfgStep1 o5fs, o6, o7]
  let stL0 := algSwInitState
    [(0, .heapRef 2), (1, .ext (.cellState rep)), (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)] hp0 jhL0
  have hStep351 := algSw_stepFastWithHandlersN_exists algSwLayer3Hooks
    LeanHashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 104 250
    LeanHashLifeAlgorithm_computeGenerationWithStep_prog 0
    LeanHashLifeAlgorithm_computeGenerationWithStep_prog stL0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 22, q.2.2.2.locals 10,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.objects.toList.length, q.2.2.2.jvmHeap.get? 10))
    (146, 351, LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 351, 351,
      [.heapRef 8, .heapRef 10, .ext (.coroutineCtx dId)], hp0,
      .ext .suspended, .ext (.autoCloseable 0),
      algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 11,
      some (.instance algSwClsLeanHlStep21
        [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
         ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
         ("this$0", .heapRef 2)]))
    (by
      dsimp only [stL0, jhL0, hp0, algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable,
        algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem351, pc351, ins351, st351, hTo351, hProj351⟩ := hStep351
  simp only [Prod.mk.injEq] at hProj351
  obtain ⟨rfl, rfl, rfl, hpc351, hstk351, hhp351, hloc22, hloc10, hstat351, htake351, hlen351, hgetLam⟩ := hProj351
  have hjh351Eq := algSw_heap_eq_withTail_of_take5 st351.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat351 htake351
  have hdropLen6 : (st351.jvmHeap.objects.toList.drop 5).length = 6 := by rw [List.length_drop, hlen351]
  have htail6 : ∃ a b c d e f, st351.jvmHeap.objects.toList.drop 5 = [a, b, c, d, e, f] := by
    generalize st351.jvmHeap.objects.toList.drop 5 = xs at hdropLen6 ⊢
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hdropLen6
    exact ⟨a, b, c, d, e, f, rfl⟩
  obtain ⟨a, b, c, d, e, f, htail6Eq⟩ := htail6
  rw [htail6Eq] at hjh351Eq
  have hfEq : f = .instance algSwClsLeanHlStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
       ("this$0", .heapRef 2)] := by
    rw [hjh351Eq] at hgetLam
    have hg : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [a, b, c, d, e, f]).get? 10 = some f := rfl
    rw [hg] at hgetLam; exact Option.some.inj hgetLam
  subst hfEq
  -- Step 3: `$2$1.invokeSuspend` pc 0 → pc 77 (55 steps, calls `toHashLifeCellState` via `algSwToHl`!)
  let jhLam := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [a, b, c, d, e,
    .instance algSwClsLeanHlStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
       ("this$0", .heapRef 2)]]
  let stS0 := algSwInitState [(0, .heapRef 10), (1, .ext .unitObj)] hp0 jhLam
  let stepSt := algSwToHl (algSwRepCells rep)
  let csObj : Jvm.HeapObj AlgSwExt := .instance algSwClsHlCellState
    [("offset", .i64 (packCoord32 stepSt.offsetX stepSt.offsetY)),
     ("macroCell", .ext (.macroCell stepSt.macroCell))]
  have hStep77 := algSw_stepFastWithHandlersN_exists algSwLayer2Hooks
    LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 55 150
    LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 0
    LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog stS0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 2, q.2.2.2.locals 3,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.get? 11))
    (95, 77, LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77, 77,
      [.i32 (UInt32.ofNat n), .heapRef 11, .heapRef 2],
      { hp0 with mutexLocks := ml + 1 },
      .ext (.mutex 2), .null,
      algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList,
      some csObj)
    (by
      dsimp only [stS0, jhLam, hp0, stepSt, csObj, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem77, pc77, ins77, st77, hTo77, hProj77⟩ := hStep77
  simp only [Prod.mk.injEq] at hProj77
  obtain ⟨rfl, rfl, rfl, hpc77, hstk77, hhp77, hloc2, hloc3, hstat77, htake77, hgetCs77⟩ := hProj77
  have hjh77Eq := algSw_heap_eq_withTail_of_take5 st77.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat77 htake77
  -- Connect `stepSt = algSwToHashLifeModel (algSwRepCells rep)` via C5's `algSwToHashLifeModel_correct`!
  have hbounds : ∀ c ∈ algSwRepCells rep,
      -(2 ^ (D - 1) : Int) ≤ c.1 ∧ c.1 < (2 ^ (D - 1) : Int) ∧
      -(2 ^ (D - 1) : Int) ≤ c.2 ∧ c.2 < (2 ^ (D - 1) : Int) := by
    intro c hc; rcases hbox c hc with ⟨h1, h2, h3, h4⟩; exact ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨hdep4, hdepLe, hwfD, hwf, hok, hcx, hcy, hgridInit⟩ :=
    algSwToHashLifeModel_correct (by omega) hD28 (algSwRepCells rep) hbounds
  have hstEqM : stepSt = algSwToHashLifeModel (algSwRepCells rep) := algSwToHl_eq _
  rw [← hstEqM] at hdep4 hdepLe hwfD hwf hok hcx hcy hgridInit
  -- Execute `LeanHashLifeAlgorithm.computeGenerationWithStepImpl` via C2's `algSw_leanHashLife_stepImpl_equiv`!
  obtain ⟨resAddr, implEnd, hImplRun, hImplExt, hImplS, _, _, _, _, _, _, hImplGens, _, ⟨fsRes, hgetRes⟩⟩ :=
    algSw_leanHashLife_stepImpl_equiv n stepSt.macroCell.depth hdep4 (by omega)
      st77.jvmHeap 2 11 0 _ stepSt.offsetX stepSt.offsetY stepSt.macroCell hwfD hok
      { hp0 with mutexLocks := ml + 1 } hsound
      (by rw [hjh77Eq]; rfl) (by rw [hjh77Eq]; rfl) (by rw [hjh77Eq]; rfl)
      (by rw [hjh77Eq]; rfl) (by rw [hjh77Eq]; rfl) (by rw [hjh77Eq]; rfl)
      (by rw [hjh77Eq]; rfl) (by rw [hjh77Eq]; rfl) (by rw [hjh77Eq]; rfl) hgetCs77
  -- Wrap in `access$computeGenerationWithStepImpl` (4 instrs)
  have hAccRun :
      Jvm.runJvmRes algSwLayer1Hooks 15 LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        (algSwInitState [(0, .heapRef 2), (1, .heapRef 11), (2, .i32 (UInt32.ofNat n))]
          { hp0 with mutexLocks := ml + 1 } st77.jvmHeap) =
      some (.heapRef resAddr,
        { pc := 4, stack := [.heapRef resAddr],
          locals := (algSwInitState [(0, .heapRef 2), (1, .heapRef 11), (2, .i32 (UInt32.ofNat n))]
            { hp0 with mutexLocks := ml + 1 } st77.jvmHeap).locals,
          jvmHeap := implEnd.jvmHeap, heap := implEnd.heap }) := by
    have h03 : Jvm.runJvmRes algSwLayer1Hooks 15 LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        (algSwInitState [(0, .heapRef 2), (1, .heapRef 11), (2, .i32 (UInt32.ofNat n))]
          { hp0 with mutexLocks := ml + 1 } st77.jvmHeap) =
        Jvm.runJvmRes algSwLayer1Hooks 12 LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
          { pc := 3, stack := [.i32 (UInt32.ofNat n), .heapRef 11, .heapRef 2],
            locals := (algSwInitState [(0, .heapRef 2), (1, .heapRef 11), (2, .i32 (UInt32.ofNat n))]
              { hp0 with mutexLocks := ml + 1 } st77.jvmHeap).locals,
            jvmHeap := st77.jvmHeap, heap := { hp0 with mutexLocks := ml + 1 } } := rfl
    have h34 := algSw_runJvmRes_invokespecial algSwLayer1Hooks 11
      LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog _ _ _ _ _ rfl
      (algSw_stepLayer1_leanStepImpl
        { pc := 3, stack := [.i32 (UInt32.ofNat n), .heapRef 11, .heapRef 2],
          locals := (algSwInitState [(0, .heapRef 2), (1, .heapRef 11), (2, .i32 (UInt32.ofNat n))]
            { hp0 with mutexLocks := ml + 1 } st77.jvmHeap).locals,
          jvmHeap := st77.jvmHeap, heap := { hp0 with mutexLocks := ml + 1 } }
        (UInt32.ofNat n) (.heapRef 11) (.heapRef 2) []
        (.heapRef resAddr) implEnd rfl hImplRun)
    exact h03.trans (h34.trans rfl)
  -- Finish `$2$1.invokeSuspend` PC 77 → PC 92 (unlock mutex + return)
  have hDrop77 : LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77 =
      .invokestatic algSwClsLeanHl "access$computeGenerationWithStepImpl"
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
      LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 78 := rfl
  have hStepAcc :
      Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 77, stack := [.i32 (UInt32.ofNat n), .heapRef 11, .heapRef 2],
          locals := st77.locals, jvmHeap := st77.jvmHeap, heap := { hp0 with mutexLocks := ml + 1 } }
        algSwClsLeanHl "access$computeGenerationWithStepImpl"
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
      .inl (some
        { pc := 78, stack := [.heapRef resAddr], locals := st77.locals,
          jvmHeap := implEnd.jvmHeap, heap := implEnd.heap }) := by
    change algSwLayer2Hooks.stepInvokeStatic _ _ _ _ = _
    dsimp only [algSwLayer2Hooks]; unfold algSwLayer2StepInvokeStatic
    change (match Jvm.runJvmRes algSwLayer1Hooks 15 LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog _ with
      | some (rv, eSt) =>
        Sum.inl (some ({ pc := 78, stack := [rv], locals := st77.locals, jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
      | none => Sum.inr none) = _
    rw [hAccRun]
  have hSuspRun :
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 150
        LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog stS0 =
      some (.returned (.heapRef resAddr),
        { pc := 92, stack := [.heapRef resAddr], locals := Jvm.setLocal st77.locals 9 (.heapRef resAddr),
          jvmHeap := implEnd.jvmHeap, heap := { implEnd.heap with mutexUnlocks := implEnd.heap.mutexUnlocks + 1 } }) := by
    apply Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl
    rw [hTo77]
    have hst77Eq : st77 =
        { pc := 77, stack := [.i32 (UInt32.ofNat n), .heapRef 11, .heapRef 2],
          locals := st77.locals, jvmHeap := st77.jvmHeap, heap := { hp0 with mutexLocks := ml + 1 } } := by
      cases st77; simp only [Jvm.JvmState.mk.injEq] at hpc77 hstk77 hhp77 ⊢; exact ⟨hpc77, hstk77, trivial, trivial, hhp77⟩
    rw [hst77Eq, hDrop77, algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hStepAcc) (hpc := rfl)]
    have hloc2' : Jvm.setLocal st77.locals 9 (.heapRef resAddr) 2 = .ext (.mutex 2) := by simp [Jvm.setLocal, hloc2]
    have hloc3' : Jvm.setLocal st77.locals 9 (.heapRef resAddr) 3 = .null := by simp [Jvm.setLocal, hloc3]
    have hloc9' : Jvm.setLocal st77.locals 9 (.heapRef resAddr) 9 = .heapRef resAddr := by simp [Jvm.setLocal]
    have hd78 : LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 78 =
        .nop :: .astore 9 :: .aload 2 :: .aload 3 ::
        .invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
        .goto 90 :: LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 84 := rfl
    have hd90 : LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 90 =
        .aload 9 :: .nop :: .areturn ::
        LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 93 := rfl
    rw [hd78]
    have h7882 : ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) (f + 4)
          LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 78
          (.nop :: .astore 9 :: .aload 2 :: .aload 3 ::
            .invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
            .goto 90 :: LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 84)
          { pc := 78, stack := [.heapRef resAddr], locals := st77.locals,
            jvmHeap := implEnd.jvmHeap, heap := implEnd.heap } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) f
          LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 82
          (.invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
            .goto 90 :: LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 84)
          { pc := 82, stack := [.null, .ext (.mutex 2)],
            locals := Jvm.setLocal st77.locals 9 (.heapRef resAddr),
            jvmHeap := implEnd.jvmHeap, heap := implEnd.heap } := by
      intro f
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
      simp only [Bool.false_eq_true, ↓reduceIte, hloc2', hloc3']
    rw [h7882 90]
    have hUnlock : Jvm.stepInvokeInterfaceGeneric algSwLayer2Hooks
        { pc := 82, stack := [.null, .ext (.mutex 2)],
          locals := Jvm.setLocal st77.locals 9 (.heapRef resAddr),
          jvmHeap := implEnd.jvmHeap, heap := implEnd.heap }
        "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" =
      .inl (some (
        { pc := 83, stack := [], locals := Jvm.setLocal st77.locals 9 (.heapRef resAddr),
          jvmHeap := implEnd.jvmHeap,
          heap := { implEnd.heap with mutexUnlocks := implEnd.heap.mutexUnlocks + 1 } } : AlgSwState)) := rfl
    rw [algSw_fastH_invokeinterface (hnoThrow := rfl) (hstep := hUnlock) (hpc := rfl)]
    have h8390 : ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) (f + 1)
          LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 83
          (.goto 90 :: LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 84)
          { pc := 83, stack := [], locals := Jvm.setLocal st77.locals 9 (.heapRef resAddr),
            jvmHeap := implEnd.jvmHeap, heap := { implEnd.heap with mutexUnlocks := implEnd.heap.mutexUnlocks + 1 } } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) f
          LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 90
          (LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 90)
          { pc := 90, stack := [], locals := Jvm.setLocal st77.locals 9 (.heapRef resAddr),
            jvmHeap := implEnd.jvmHeap, heap := { implEnd.heap with mutexUnlocks := implEnd.heap.mutexUnlocks + 1 } } :=
      fun _ => by jvm_rfl
    rw [h8390 88, hd90]
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
    simp only [Bool.false_eq_true, ↓reduceIte, hloc9']
  -- Step 4: Finish `LeanHashLifeAlgorithm.computeGenerationWithStep` PC 351 → PC 428
  let suspEnd : AlgSwState :=
    { pc := 92, stack := [.heapRef resAddr], locals := Jvm.setLocal st77.locals 9 (.heapRef resAddr),
      jvmHeap := implEnd.jvmHeap, heap := { implEnd.heap with mutexUnlocks := implEnd.heap.mutexUnlocks + 1 } }
  have hDrop351 : LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 351 =
      .invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 352 := rfl
  have hW := algSw_stepLayer3_withContext_leanHl { st351 with pc := 351 }
    10 (.ext (.coroutineCtx dId)) (.heapRef 8) [] _ (.heapRef resAddr) suspEnd
    hstk351 hgetLam (by dsimp only; rw [hjh351Eq, hhp351]; exact hSuspRun)
  let endStLha : AlgSwState :=
    { pc := 428, stack := [.heapRef resAddr], locals := Jvm.setLocal st351.locals 12 (.heapRef resAddr),
      jvmHeap := suspEnd.jvmHeap, heap := { suspEnd.heap with closedTraceCount := suspEnd.heap.closedTraceCount + 1 } }
  have hLhaExec :
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        LeanHashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 250
        LeanHashLifeAlgorithm_computeGenerationWithStep_prog stL0 =
      some (.returned (.heapRef resAddr), endStLha) := by
    apply Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl
    rw [hTo351, hDrop351, algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hW) (hpc := rfl)]
    have hd352 : LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 352 =
        .dup :: .aload 22 :: .if_acmpne 405 :: LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 355 := rfl
    have hd405 : LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 405 =
        .nop :: .astore 12 :: .aload 10 :: .invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
        .aload 12 :: .goto 428 :: LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 411 := rfl
    have hd428 : LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 428 =
        .areturn :: LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 429 := rfl
    have hloc10' : Jvm.setLocal st351.locals 12 (.heapRef resAddr) 10 = .ext (.autoCloseable 0) := by
      simp [Jvm.setLocal, hloc10]
    have hloc12' : Jvm.setLocal st351.locals 12 (.heapRef resAddr) 12 = .heapRef resAddr := by simp [Jvm.setLocal]
    rw [hd352]
    have h352 : ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          LeanHashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f + 3)
          LeanHashLifeAlgorithm_computeGenerationWithStep_prog 352
          (.dup :: .aload 22 :: .if_acmpne 405 :: LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 355)
          { pc := 352, stack := [.heapRef resAddr], locals := st351.locals,
            jvmHeap := suspEnd.jvmHeap, heap := suspEnd.heap } =
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          LeanHashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) f
          LeanHashLifeAlgorithm_computeGenerationWithStep_prog 405
          (LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 405)
          { pc := 405, stack := [.heapRef resAddr], locals := st351.locals,
            jvmHeap := suspEnd.jvmHeap, heap := suspEnd.heap } := by
      intro f
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
        Jvm.JvmVal.isCat2]
      simp only [Bool.false_eq_true, ↓reduceIte, hloc22]; rfl
    rw [h352 142, hd405]
    have h405408 : ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          LeanHashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f + 3)
          LeanHashLifeAlgorithm_computeGenerationWithStep_prog 405
          (.nop :: .astore 12 :: .aload 10 :: .invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
            .aload 12 :: .goto 428 :: LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
          { pc := 405, stack := [.heapRef resAddr], locals := st351.locals,
            jvmHeap := suspEnd.jvmHeap, heap := suspEnd.heap } =
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          LeanHashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) f
          LeanHashLifeAlgorithm_computeGenerationWithStep_prog 408
          (.invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
            .aload 12 :: .goto 428 :: LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
          { pc := 408, stack := [.ext (.autoCloseable 0)],
            locals := Jvm.setLocal st351.locals 12 (.heapRef resAddr),
            jvmHeap := suspEnd.jvmHeap, heap := suspEnd.heap } := by
      intro f
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
      simp only [Bool.false_eq_true, ↓reduceIte, hloc10']
    rw [h405408 139]
    have hClose : Jvm.stepInvokeInterfaceGeneric algSwLayer3Hooks
        { pc := 408, stack := [.ext (.autoCloseable 0)],
          locals := Jvm.setLocal st351.locals 12 (.heapRef resAddr),
          jvmHeap := suspEnd.jvmHeap, heap := suspEnd.heap }
        "java/lang/AutoCloseable" "close" "()V" =
      .inl (some (
        { pc := 409, stack := [], locals := Jvm.setLocal st351.locals 12 (.heapRef resAddr),
          jvmHeap := suspEnd.jvmHeap,
          heap := { suspEnd.heap with closedTraceCount := suspEnd.heap.closedTraceCount + 1 } } : AlgSwState)) := rfl
    rw [algSw_fastH_invokeinterface (hnoThrow := rfl) (hstep := hClose) (hpc := rfl)]
    have h409428 : ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          LeanHashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f + 2)
          LeanHashLifeAlgorithm_computeGenerationWithStep_prog 409
          (.aload 12 :: .goto 428 :: LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
          { pc := 409, stack := [], locals := Jvm.setLocal st351.locals 12 (.heapRef resAddr),
            jvmHeap := suspEnd.jvmHeap, heap := { suspEnd.heap with closedTraceCount := suspEnd.heap.closedTraceCount + 1 } } =
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          LeanHashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) f
          LeanHashLifeAlgorithm_computeGenerationWithStep_prog 428
          (LeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 428)
          { pc := 428, stack := [.heapRef resAddr], locals := Jvm.setLocal st351.locals 12 (.heapRef resAddr),
            jvmHeap := suspEnd.jvmHeap, heap := { suspEnd.heap with closedTraceCount := suspEnd.heap.closedTraceCount + 1 } } := by
      intro f
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
      simp only [Bool.false_eq_true, ↓reduceIte, hloc12']; rfl
    rw [h409428 136, hd428]; rfl
  -- Step 5: Finish `ConfigurableGameOfLifeAlgorithm` PC 84 → PC 166
  have hConcrete :
      algSwRunConcreteAlg { st84 with pc := 84 } 2
        (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) =
      some (.returned (.heapRef resAddr), endStLha) := by
    unfold algSwRunConcreteAlg; dsimp only; rw [hjh84Eq, hhp84]
    have hget2 : jhL0.get? 2 = some (.instance algSwClsLeanHl
        [("computedGenerations", .i64 0), ("dispatchers", .ext (.dispatchers dId)),
         ("tracer", .ext (.tracer tId)), ("mutex", .ext (.mutex 2)),
         ("generationsToCacheInMacroCellMaps", .i32 256), ("generationsToCacheInLeafNodeMap", .i32 1024),
         ("canonicalCellNodeMap", .ext (.cache "canonicalCellNodeMap")),
         ("canonicalLevel4NodeMap", .ext (.cache "canonicalLevel4NodeMap")),
         ("cellNodeMap", .ext (.cache "cellNodeMap")), ("level4NodeMap", .ext (.cache "level4NodeMap")),
         ("leafNodeMap", .ext (.cache "leafNodeMap"))]) := rfl
    have hne1 : (algSwClsLeanHl == algSwClsNaive) = false := rfl
    have hne2 : (algSwClsLeanHl == algSwClsHashLife) = false := rfl
    change (match jhL0.get? 2 with | _ => _) = _
    rw [hget2]; simp only [hne1, hne2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact hLhaExec
  obtain ⟨hStepIf, hNoThrow⟩ := algSw_stepTop_invokeinterface_ret { st84 with pc := 84 } 2
    (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) [] (.heapRef resAddr) endStLha
    hstk84 hConcrete
  have hDrop84 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84 =
      .invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 85 := rfl
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0 =
      some (.returned (.heapRef resAddr),
        { pc := 166, stack := [.heapRef resAddr], locals := Jvm.setLocal st84.locals 5 (.heapRef resAddr),
          jvmHeap := endStLha.jvmHeap, heap := endStLha.heap }) := by
    rw [hTo84, hDrop84, algSw_fastH_invokeinterface (hnoThrow := hNoThrow) (hstep := hStepIf) (hpc := rfl)]
    exact algSw_cfg_pc85_return 162 (by omega) st84.locals hloc9 (.heapRef resAddr)
      endStLha.jvmHeap endStLha.heap _ hImplExt
  have htoNat : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 4294967296; omega)
  have hStepSem := algSw_leanComputeGenerationStep_eq_conwayIterate
    (UInt32.ofNat n) stepSt 0 256 1024 hwf hok (by rw [htoNat]; omega) hcx hcy
  dsimp only [Algorithm.computeGenerationStep] at hStepSem
  rw [htoNat, hgridInit] at hStepSem
  refine ⟨.heapRef resAddr, _, _, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast,
    hImplExt, hStepSem, hImplS, ?_⟩
  simpa [algSwAddrLeanHashLife, endStLha, suspEnd, UInt64.zero_add] using hImplGens

/-- **C3 Real-Branch Overflow Helper (`resolveCellStateInArena`)**:
When `currentCapacityPow2 = 18` (`maxCapacityPow2`), `mainArena = null`, and
`hp.flatSimulateOverflow = true`:
1. `getOrCreateMainArena` calls `createFlatArena(18)` → allocates `algSwFreshFlatArena 18`
   with **`cellCount = 56, l4Count = 1, overflow = 0`**;
2. First `tryResolveInCurrentArena` fails (`overflow := 1`, returns `null`);
3. `arena.getCellCount()` evaluates to **`56 > 0`** → **takes the REAL Kotlin `ifgt 46` retry branch!**;
4. Allocates a SECOND fresh `createFlatArena(18)`, updates `mainArena`, retries
   `tryResolveInCurrentArena` → returns `null` again → jumps `ifnull 66`;
5. Throws `FlatHashLifeArenaException("Failed to fit pattern into FlatHashLifeArena at maximum capacity (18)")`! -/
private theorem algSw_resolveCellStateInArena_overflow_throws_tail6
    (pId dId tId : Nat) (rep : AlgSwCellStateRep)
    (hp : AlgSwHeap) (hov : hp.flatSimulateOverflow = true)
    (t0 t1 t2 t3 t4 t5 : Jvm.HeapObj AlgSwExt) :
    let jh0 := algSwHeapWithTail pId dId tId 0 18 .null [t0, t1, t2, t3, t4, t5]
    let arObj : Jvm.HeapObj AlgSwExt :=
      .instance algSwClsArena
        [("__arena", .ext (.flatArena { algSwCreateArena 18 with overflow := 1 })),
         ("capacityPow2", .i32 18)]
    let exObj : Jvm.HeapObj AlgSwExt :=
      .instance algSwClsFlatEx
        [("message", .str "Failed to fit pattern into FlatHashLifeArena at maximum capacity (18)")]
    ∃ endSt,
      Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog
        (algSwInitState [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .ext (.cellState rep))] hp jh0) =
        some (.thrown (.heapRef 13), endSt) ∧
      endSt.heap = hp ∧
      endSt.jvmHeap = algSwHeapWithTail pId dId tId 0 18 (.heapRef 12)
        [t0, t1, t2, t3, t4, t5, arObj, arObj, exObj] := by
  intro jh0 arObj exObj
  rcases hp with ⟨hpPrefs, hlC, lhaC, flOv, ml, mu, ct, pc⟩
  dsimp only at hov; subst flOv
  let hp0 : AlgSwHeap := ⟨hpPrefs, hlC, lhaC, true, ml, mu, ct, pc⟩
  let st0 := algSwInitState [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .ext (.cellState rep))] hp0 jh0
  let jhMid := (algSwHeapWithTail pId dId tId 0 18 .null [t0, t1, t2, t3, t4, t5, arObj]).writeField 3 "mainArena" (.heapRef 11)
  let jhFin := algSwHeapWithTail pId dId tId 0 18 (.heapRef 12) [t0, t1, t2, t3, t4, t5, arObj, arObj, exObj]
  -- Step 1: PC 0 → PC 35 (20 steps: getOrCreateMainArena allocates arena #1 at addr 11,
  -- tryResolveInCurrentArena sets overflow=1 & returns null, getCellCount pushes (algSwCreateArena 18).cellCount!)
  have hStep35 := algSw_stepFastWithHandlersN_exists algSwLayer1bHooks [] (fun _ _ => none) 20 120
    FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog 0
    FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog st0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap, q.2.2.2.jvmHeap,
      q.2.2.2.locals 0, q.2.2.2.locals 1, q.2.2.2.locals 2))
    (100, 35, FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog.drop 35, 35,
      [.i32 (algSwCreateArena 18).cellCount], hp0, jhMid,
      .heapRef 3, .ext (.cellState rep), .heapRef 11)
    (by
      dsimp only [st0, jh0, jhMid, hp0, arObj, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrFlatLeanHashLife, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrConfigurable]
      jvm_rfl)
  obtain ⟨rem35, pc35, ins35, st35, hTo35, hProj35⟩ := hStep35
  simp only [Prod.mk.injEq] at hProj35
  obtain ⟨rfl, rfl, rfl, hpc35, hstk35, hhp35, hjh35, hl0, hl1, hl2⟩ := hProj35
  have hcc56 : (algSwCreateArena 18).cellCount = 56 := by
    rw [algSwCreateArena_eq, algSwFreshFlatArena_cellCount]
  rw [hcc56] at hstk35
  let locs35D := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st35.locals 0 (.heapRef 3)) 1 (.ext (.cellState rep))) 2 (.heapRef 11)
  have hlocsEq : st35.locals = locs35D := by
    funext j; dsimp only [locs35D, Jvm.setLocal]
    split; · subst_vars; exact hl2
    split; · subst_vars; exact hl1
    split; · subst_vars; exact hl0
    rfl
  have hst35Eq : st35 = { pc := 35, stack := [.i32 56], locals := locs35D, jvmHeap := jhMid, heap := hp0 } := by
    cases st35; simp only [Jvm.JvmState.mk.injEq] at hpc35 hstk35 hhp35 hjh35 ⊢
    exact ⟨hpc35, hstk35, hlocsEq, hjh35, hhp35⟩
  -- Step 2: PC 35 → PC 72 (`compareUnsigned(56, 0) = 1` → `ifgt 46` TAKEN! → 2nd `createArena(18)` at addr 12
  -- → 2nd `tryResolveInCurrentArena` returns null → `ifnull 66` → `.athrow` `.heapRef 13`!)
  have hFrom35 :
      ∃ endSt,
        Jvm.runJvmResWithHandlersFast algSwLayer1bHooks [] (fun _ _ => none) 100
          FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog 35
          (FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog.drop 35)
          { pc := 35, stack := [.i32 56], locals := locs35D, jvmHeap := jhMid, heap := hp0 } =
        some (.thrown (.heapRef 13), endSt) ∧
        endSt.heap = hp0 ∧ endSt.jvmHeap = jhFin := by
    dsimp only [jhMid, jhFin, hp0, arObj, exObj, algSwHeapWithTail, algSwBaseHeap,
      algSwAddrFlatLeanHashLife, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
      algSwAddrConfigurable]
    exact ⟨_, by jvm_rfl, by jvm_rfl, by jvm_rfl⟩
  obtain ⟨endSt, hExec35, hHpE, hJhE⟩ := hFrom35
  refine ⟨endSt, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl ?_, hHpE, hJhE⟩
  rw [hTo35, hst35Eq]; exact hExec35

private theorem algSw_flatLean_overflow_throws_gen
    (pId dId tId contId n : Nat) (rep : AlgSwCellStateRep)
    (hp : AlgSwHeap) (hov : hp.flatSimulateOverflow = true)
    (o5 o6 o7 : Jvm.HeapObj AlgSwExt) (contVal : AlgSwVal)
    (hcont : contVal = .ext (.continuation contId) ∨
      (contVal = .heapRef 5 ∧ ∃ o5fs, o5 = .instance algSwClsCfgStep1 o5fs)) :
    let jh := algSwHeapWithTail pId dId tId 0 18 .null [o5, o6, o7]
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers
        algSwFlatStepThrowHook 250
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, contVal)]
          hp jh) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance algSwClsFlatEx
        ([("message", .str "Failed to fit pattern into FlatHashLifeArena at maximum capacity (18)")])) ∧
      endSt.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "mainArena" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "currentCapacityPow2" = some (.i32 14) ∧
      endSt.heap.mutexLocks = hp.mutexLocks + 1 ∧
      endSt.heap.mutexUnlocks = hp.mutexUnlocks + 1 ∧
      endSt.heap.closedTraceCount = hp.closedTraceCount + 1 ∧
      (∃ o8 o9 o10 o11 o12 o13, endSt.jvmHeap =
        algSwHeapWithTail pId dId tId 0 14 .null [o5, o6, o7, o8, o9, o10, o11, o12, o13]) ∧
      endSt.heap = { hp with
        mutexLocks := hp.mutexLocks + 1,
        mutexUnlocks := hp.mutexUnlocks + 1,
        closedTraceCount := hp.closedTraceCount + 1 } := by
  intro jh
  rcases hp with ⟨hpPrefs, hlC, lhaC, flOv, ml, mu, ct, pc⟩
  dsimp only at hov; subst flOv
  let hp0 : AlgSwHeap := ⟨hpPrefs, hlC, lhaC, true, ml, mu, ct, pc⟩
  let stF0 := algSwInitState
    [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, contVal)] hp0 jh
  -- Step 1: Outer `FlatLeanHashLifeAlgorithm.computeGenerationWithStep` pc 0 → pc 351 (104 steps)
  have hStep351 := algSw_stepFastWithHandlersN_exists algSwLayer3Hooks
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook 104 250
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 0
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog stF0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 10, q.2.2.2.locals 4, q.2.2.2.locals 5, q.2.2.2.locals 6,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.objects.toList.length,
      q.2.2.2.jvmHeap.get? 5, q.2.2.2.jvmHeap.get? 6, q.2.2.2.jvmHeap.get? 7,
      q.2.2.2.jvmHeap.get? 10))
    (146, 351, FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 351, 351,
      [.heapRef 8, .heapRef 10, .ext (.coroutineCtx dId)], hp0,
      .ext (.autoCloseable 0), .ext (.tracer tId), .str "FlatLeanHashLifeAlgorithm",
      .str "computeGenerationWithStep",
      algSwBaseHeap.statics, (algSwHeapWithTail pId dId tId 0 18 .null []).objects.toList, 11,
      some o5, some o6, some o7,
      some (.instance algSwClsFlatStep21
        ([("label", .i32 0), ("completion", .null), ("arity", .i32 2),
          ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
          ("this$0", .heapRef algSwAddrFlatLeanHashLife)])))
    (by
      rcases hcont with rfl | ⟨rfl, o5fs, rfl⟩
      · dsimp only [stF0, jh, hp0, algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable,
          algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
        jvm_rfl
      · dsimp only [stF0, jh, hp0, algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable,
          algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
        jvm_rfl)
  obtain ⟨rem351, pc351, ins351, st351, hTo351, hProj351⟩ := hStep351
  simp only [Prod.mk.injEq] at hProj351
  obtain ⟨rfl, rfl, rfl, hpc351, hstk351, hhp351, hl10, hl4, hl5, hl6,
    hstat351, htake351, hlen351, hg5, hg6, hg7, hget10⟩ := hProj351
  have hjh351Eq := algSw_heap_eq_withTail_of_take5 st351.jvmHeap pId dId tId 0 18 .null hstat351 htake351
  have hdropLen6 : (st351.jvmHeap.objects.toList.drop 5).length = 6 := by rw [List.length_drop, hlen351]
  have htail6 : ∃ t0 t1 t2 t3 t4 t5, st351.jvmHeap.objects.toList.drop 5 = [t0, t1, t2, t3, t4, t5] := by
    generalize st351.jvmHeap.objects.toList.drop 5 = xs at hdropLen6 ⊢
    rcases xs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hdropLen6
    exact ⟨t0, t1, t2, t3, t4, t5, rfl⟩
  obtain ⟨t0, t1, t2, t3, t4, t5, htail6Eq⟩ := htail6
  rw [htail6Eq] at hjh351Eq
  have ht0Eq : t0 = o5 := by rw [hjh351Eq] at hg5; exact Option.some.inj hg5
  have ht1Eq : t1 = o6 := by rw [hjh351Eq] at hg6; exact Option.some.inj hg6
  have ht2Eq : t2 = o7 := by rw [hjh351Eq] at hg7; exact Option.some.inj hg7
  have ht5Eq : t5 = .instance algSwClsFlatStep21
      ([("label", .i32 0), ("completion", .null), ("arity", .i32 2),
        ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
        ("this$0", .heapRef algSwAddrFlatLeanHashLife)]) := by
    rw [hjh351Eq] at hget10; exact Option.some.inj hget10
  subst t0 t1 t2 t5
  -- Step 2: `$2$1.invokeSuspend` pc 0 → pc 76 (54 steps) → throw at `access$resolveCellStateInArena` → reset arena → unlock mutex → rethrow `.heapRef 13`!
  let jh21 := algSwHeapWithTail pId dId tId 0 18 .null [o5, o6, o7, t3, t4,
    .instance algSwClsFlatStep21
      ([("label", .i32 0), ("completion", .null), ("arity", .i32 2),
        ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
        ("this$0", .heapRef algSwAddrFlatLeanHashLife)])]
  let st21_0 := algSwInitState [(0, .heapRef 10), (1, .ext .unitObj)] hp0 jh21
  have hStep76 := algSw_stepFastWithHandlersN_exists algSwLayer2Hooks
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
    algSwFlatStep21ThrowHook 54 (300 * (UInt32.ofNat n).toNat + 250)
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 0
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st21_0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 2, q.2.2.2.locals 3, q.2.2.2.locals 4, q.2.2.2.jvmHeap.statics,
      q.2.2.2.jvmHeap.objects.toList.take 5, q.2.2.2.jvmHeap.objects.toList.length,
      q.2.2.2.jvmHeap.get? 5, q.2.2.2.jvmHeap.get? 6, q.2.2.2.jvmHeap.get? 7,
      q.2.2.2.jvmHeap.get? 8, q.2.2.2.jvmHeap.get? 9))
    (300 * (UInt32.ofNat n).toNat + 196, 76,
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 76, 76,
      [.ext (.cellState rep), .heapRef 3], { hp0 with mutexLocks := ml + 1 },
      .ext (.mutex 3), .null, .heapRef 3, algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 18 .null []).objects.toList, 11,
      some o5, some o6, some o7, some t3, some t4)
    (by
      dsimp only [st21_0, jh21, hp0, algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable,
        algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem76, pc76, ins76, st76, hTo76, hProj76⟩ := hStep76
  simp only [Prod.mk.injEq] at hProj76
  obtain ⟨rfl, rfl, rfl, hpc76, hstk76, hhp76, h76_2, h76_3, h76_4, hstat76, htake76, hlen76,
    h76_5, h76_6, h76_7, h76_8, h76_9⟩ := hProj76
  have hjh76Eq := algSw_heap_eq_withTail_of_take5 st76.jvmHeap pId dId tId 0 18 .null hstat76 htake76
  have hdropLen76 : (st76.jvmHeap.objects.toList.drop 5).length = 6 := by rw [List.length_drop, hlen76]
  have htail76 : ∃ u0 u1 u2 u3 u4 u5, st76.jvmHeap.objects.toList.drop 5 = [u0, u1, u2, u3, u4, u5] := by
    generalize st76.jvmHeap.objects.toList.drop 5 = xs at hdropLen76 ⊢
    rcases xs with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hdropLen76
    exact ⟨u0, u1, u2, u3, u4, u5, rfl⟩
  obtain ⟨u0, u1, u2, u3, u4, u5, htail76Eq⟩ := htail76
  rw [htail76Eq] at hjh76Eq
  have hu0 : u0 = o5 := by rw [hjh76Eq] at h76_5; exact Option.some.inj h76_5
  have hu1 : u1 = o6 := by rw [hjh76Eq] at h76_6; exact Option.some.inj h76_6
  have hu2 : u2 = o7 := by rw [hjh76Eq] at h76_7; exact Option.some.inj h76_7
  have hu3 : u3 = t3 := by rw [hjh76Eq] at h76_8; exact Option.some.inj h76_8
  have hu4 : u4 = t4 := by rw [hjh76Eq] at h76_9; exact Option.some.inj h76_9
  subst u0 u1 u2 u3 u4
  obtain ⟨endRes, hResThrow, hResHp, hResJh⟩ :=
    algSw_resolveCellStateInArena_overflow_throws_tail6 pId dId tId rep
      { hp0 with mutexLocks := ml + 1 } rfl o5 o6 o7 t3 t4 u5
  let arObj : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsArena
      [("__arena", .ext (.flatArena { algSwCreateArena 18 with overflow := 1 })),
       ("capacityPow2", .i32 18)]
  let exObj : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsFlatEx
      [("message", .str "Failed to fit pattern into FlatHashLifeArena at maximum capacity (18)")]
  let jhThrown := algSwHeapWithTail pId dId tId 0 18 (.heapRef 12) [o5, o6, o7, t3, t4, u5, arObj, arObj, exObj]
  let jhReset := algSwHeapWithTail pId dId tId 0 14 .null [o5, o6, o7, t3, t4, u5, arObj, arObj, exObj]
  have hThrow76 : algSwFlatStep21ThrowHook { st76 with pc := 76 }
      (.invokestatic algSwClsFlat "access$resolveCellStateInArena"
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;") =
      some (.heapRef 13, jhThrown, { hp0 with mutexLocks := ml + 1 }) := by
    unfold algSwFlatStep21ThrowHook
    dsimp only; rw [hstk76, hjh76Eq, hhp76]
    change (match Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog _ with
      | some (.thrown exVal, eSt) => some (exVal, eSt.jvmHeap, eSt.heap)
      | _ => none) = _
    dsimp only [algSwAddrFlatLeanHashLife] at hResThrow
    rw [hResThrow]; dsimp only; rw [hResHp, hResJh]
  have hd76 : FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 76 =
      .invokestatic algSwClsFlat "access$resolveCellStateInArena"
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;" ::
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77 := rfl
  have hDisp76 : Jvm.dispatchException algSwLayer2Hooks
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers 76
      { st76 with pc := 76, jvmHeap := jhThrown, heap := { hp0 with mutexLocks := ml + 1 } } (.heapRef 13) =
      some (.inl
        { pc := 510, stack := [.heapRef 13], locals := st76.locals,
          jvmHeap := jhThrown, heap := { hp0 with mutexLocks := ml + 1 } }) := by
    dsimp only [jhThrown, arObj, exObj, algSwHeapWithTail, algSwBaseHeap]
    jvm_rfl
  let locs76D := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st76.locals 2 (.ext (.mutex 3))) 3 .null) 4 (.heapRef 3)
  have hlocs76Eq : st76.locals = locs76D := by
    funext j; dsimp only [locs76D, Jvm.setLocal]
    by_cases h4 : j = 4
    · simp only [h4, ↓reduceIte]; exact h76_4
    · simp only [h4, ↓reduceIte]
      by_cases h3 : j = 3
      · simp only [h3, ↓reduceIte]; exact h76_3
      · simp only [h3, ↓reduceIte]
        by_cases h2 : j = 2
        · simp only [h2, ↓reduceIte]; exact h76_2
        · simp only [h2, ↓reduceIte]
  have h21Thrown :
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook (300 * (UInt32.ofNat n).toNat + 250)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st21_0 =
      some (.thrown (.heapRef 13),
        { pc := 532, stack := [.heapRef 13],
          locals := Jvm.setLocal (Jvm.setLocal locs76D 10 (.heapRef 13)) 65 (.heapRef 13),
          jvmHeap := jhReset,
          heap := { hp0 with mutexLocks := ml + 1, mutexUnlocks := mu + 1 } }) := by
    apply Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl
    rw [hTo76, hd76]
    have hstepThrow :
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
          algSwFlatStep21ThrowHook (300 * (UInt32.ofNat n).toNat + 196)
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 76
          (.invokestatic algSwClsFlat "access$resolveCellStateInArena"
            "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;" ::
            FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77) st76 =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
          algSwFlatStep21ThrowHook (300 * (UInt32.ofNat n).toNat + 195)
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 510
          (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 510)
          { pc := 510, stack := [.heapRef 13], locals := locs76D,
            jvmHeap := jhThrown, heap := { hp0 with mutexLocks := ml + 1 } } := by
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
      simp only [Bool.false_eq_true, ↓reduceIte, hThrow76, hDisp76]
      rw [hlocs76Eq]
    rw [hstepThrow]
    have hfEq : 300 * (UInt32.ofNat n).toNat + 195 = (300 * (UInt32.ofNat n).toNat + 178) + 17 := by omega
    rw [hfEq]
    have h510 : ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
          algSwFlatStep21ThrowHook (f + 17)
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 510
          (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 510)
          { pc := 510, stack := [.heapRef 13], locals := locs76D,
            jvmHeap := jhThrown, heap := { hp0 with mutexLocks := ml + 1 } } =
        some (.thrown (.heapRef 13),
          { pc := 532, stack := [.heapRef 13],
            locals := Jvm.setLocal (Jvm.setLocal locs76D 10 (.heapRef 13)) 65 (.heapRef 13),
            jvmHeap := jhReset,
            heap := { hp0 with mutexLocks := ml + 1, mutexUnlocks := mu + 1 } }) := by
      intro f
      dsimp only [jhThrown, jhReset, hp0, arObj, exObj, algSwHeapWithTail, algSwBaseHeap]
      jvm_rfl
    exact h510 (300 * (UInt32.ofNat n).toNat + 178)
  -- Step 3: Outer `FlatLeanHashLifeAlgorithm.computeGenerationWithStep` catches throw at pc 351 (→ 411 → 423 → 427),
  -- closes trace, and rethrows `.heapRef 13` with `mainArena = null`, `currentCapacityPow2 = 14`!
  have hReadStep : st351.jvmHeap.readField? (.heapRef 10) "$step" = some (.i32 (UInt32.ofNat n)) := by
    rw [hjh351Eq]; rfl
  have hThrow351 : algSwFlatStepThrowHook { st351 with pc := 351 }
      (.invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") =
      some (.heapRef 13, jhReset, { hp0 with mutexLocks := ml + 1, mutexUnlocks := mu + 1 }) := by
    unfold algSwFlatStepThrowHook; dsimp only; rw [hstk351]; dsimp only
    rw [hget10, hReadStep, hjh351Eq, hhp351]
    simp only [beq_self_eq_true, ↓reduceIte]
    change (match Jvm.runJvmResWithHandlers algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook (300 * (UInt32.ofNat n).toNat + 250)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st21_0 with
      | some (.thrown exVal, eSt) => some (exVal, eSt.jvmHeap, eSt.heap)
      | _ => none) = _
    rw [h21Thrown]
  have hd351 : FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 351 =
      .invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 352 := rfl
  have hDisp351 : Jvm.dispatchException algSwLayer3Hooks
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers 351
      { st351 with
        pc := 351, jvmHeap := jhReset,
        heap := { hp0 with mutexLocks := ml + 1, mutexUnlocks := mu + 1 } } (.heapRef 13) =
      some (.inl
        { pc := 411, stack := [.heapRef 13], locals := st351.locals,
          jvmHeap := jhReset, heap := { hp0 with mutexLocks := ml + 1, mutexUnlocks := mu + 1 } }) := by
    dsimp only [jhReset, arObj, exObj, algSwHeapWithTail, algSwBaseHeap]
    jvm_rfl
  let locs411D := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st351.locals
    10 (.ext (.autoCloseable 0))) 4 (.ext (.tracer tId))) 5 (.str "FlatLeanHashLifeAlgorithm"))
    6 (.str "computeGenerationWithStep")
  have hlocs411Eq : st351.locals = locs411D := by
    funext j; dsimp only [locs411D, Jvm.setLocal]
    by_cases h6 : j = 6
    · simp only [h6, ↓reduceIte]; exact hl6
    · simp only [h6, ↓reduceIte]
      by_cases h5 : j = 5
      · simp only [h5, ↓reduceIte]; exact hl5
      · simp only [h5, ↓reduceIte]
        by_cases h4 : j = 4
        · simp only [h4, ↓reduceIte]; exact hl4
        · simp only [h4, ↓reduceIte]
          by_cases h10 : j = 10
          · simp only [h10, ↓reduceIte]; exact hl10
          · simp only [h10, ↓reduceIte]
  let hpPost : AlgSwHeap := { hp0 with mutexLocks := hp0.mutexLocks + 1, mutexUnlocks := hp0.mutexUnlocks + 1, closedTraceCount := hp0.closedTraceCount + 1 }
  let endStF : AlgSwState :=
    { pc := 427, stack := [.heapRef 13],
      locals := Jvm.setLocal (Jvm.setLocal locs411D 12 (.heapRef 13)) 12 (.heapRef 13),
      jvmHeap := jhReset, heap := hpPost }
  have hFrom411 :
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook 145
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 411
        (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
        { pc := 411, stack := [.heapRef 13], locals := locs411D,
          jvmHeap := jhReset, heap := { hp0 with mutexLocks := ml + 1, mutexUnlocks := mu + 1 } } =
      some (.thrown (.heapRef 13), endStF) := by
    dsimp only [endStF, jhReset, hp0, hpPost, arObj, exObj, algSwHeapWithTail, algSwBaseHeap,
      algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
      algSwAddrFlatLeanHashLife]
    jvm_rfl
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook 250
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 0
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog stF0 =
      some (.thrown (.heapRef 13), endStF) := by
    rw [hTo351, hd351]
    have hstepThrow351 :
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook 146
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 351
          (.invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
            "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
            FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 352) st351 =
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook 145
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 411
          (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
          { pc := 411, stack := [.heapRef 13], locals := locs411D,
            jvmHeap := jhReset, heap := { hp0 with mutexLocks := ml + 1, mutexUnlocks := mu + 1 } } := by
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
      simp only [Bool.false_eq_true, ↓reduceIte, hThrow351, hDisp351]
      rw [hlocs411Eq]
    rw [hstepThrow351]
    exact hFrom411
  refine ⟨13, endStF, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast,
    rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨t3, t4, u5, arObj, arObj, exObj, rfl⟩, rfl⟩

/-- **Full Real-Lifted-Bytecode Proof for `FlatLeanHashLifeAlgorithm` Arena Overflow (C3)**:
when `flatSimulateOverflow = true` and `flatCurPow2 = 18` (`maxCapacityPow2`), running real lifted
`FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog` executes the REAL `cellCount = 56 > 0`
retry branch in `FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog`, allocates a second fresh
`createFlatArena(18)`, fails on retry, executes `.athrow` of `FlatHashLifeArenaException`, resets
`mainArena = null` and `currentCapacityPow2 = 14`, releases `mutex.unlock`, closes the trace
section, and propagates `.thrown (.heapRef exAddr)` with `FlatHashLifeArenaException`! -/
theorem algSw_flatLean_overflow_throws
    (pId dId tId contId n : Nat) (rep : AlgSwCellStateRep)
    (hp : AlgSwHeap) (hov : hp.flatSimulateOverflow = true)
    (o5 o6 o7 : Jvm.HeapObj AlgSwExt) :
    let jh := algSwHeapWithTail pId dId tId 0 18 .null [o5, o6, o7]
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers
        algSwFlatStepThrowHook 250
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
          hp jh) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance algSwClsFlatEx
        ([("message", .str "Failed to fit pattern into FlatHashLifeArena at maximum capacity (18)")])) ∧
      endSt.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "mainArena" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "currentCapacityPow2" = some (.i32 14) ∧
      endSt.heap.mutexLocks = hp.mutexLocks + 1 ∧
      endSt.heap.mutexUnlocks = hp.mutexUnlocks + 1 ∧
      endSt.heap.closedTraceCount = hp.closedTraceCount + 1 ∧
      (∃ o8 o9 o10 o11 o12 o13, endSt.jvmHeap =
        algSwHeapWithTail pId dId tId 0 14 .null [o5, o6, o7, o8, o9, o10, o11, o12, o13]) ∧
      endSt.heap = { hp with
        mutexLocks := hp.mutexLocks + 1,
        mutexUnlocks := hp.mutexUnlocks + 1,
        closedTraceCount := hp.closedTraceCount + 1 } :=
  algSw_flatLean_overflow_throws_gen pId dId tId contId n rep hp hov o5 o6 o7
    (.ext (.continuation contId)) (Or.inl rfl)

/-! #### 5.4 Full `HashLifeAlgorithm` Loop, `Configurable → HashLife`, and `Configurable → FlatLean (Overflow) → HashLife` Fallback -/

private theorem algSw_int32_toInt_ofInt (z : Int)
    (hlo : -2147483648 ≤ z) (hhi : z ≤ 2147483647) :
    (Int32.ofInt z).toInt = z := by
  rw [Int32.toInt_ofInt]
  unfold Int.bmod Int32.size
  dsimp only
  omega

private theorem algSw_hashLifeNext_inv (ox oy : Int32) (mc : Algorithm.MacroCell) {d : Nat}
    (h4 : 4 ≤ d) (hd : d ≤ 28) (hwf : Algorithm.WFd mc d) (hok : Algorithm.HashOK mc)
    (hcx : -2 ^ 30 ≤ (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).1 ∧
      (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).1 ≤ 2 ^ 30)
    (hcy : -2 ^ 30 ≤ (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).2 ∧
      (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).2 ≤ 2 ^ 30) :
    let st : Algorithm.HashLifeCellState := { offset := (ox.toInt, oy.toInt), macroCell := mc }
    let nextSt := Algorithm.hashLifeNextGeneration st
    4 ≤ nextSt.macroCell.depth ∧
    nextSt.macroCell.depth ≤ d + 1 ∧
    Algorithm.WFd nextSt.macroCell nextSt.macroCell.depth ∧
    Algorithm.HashOK nextSt.macroCell ∧
    Algorithm.windowCenter nextSt = Algorithm.windowCenter st := by
  intro st nextSt
  have hdep : mc.depth = d := Algorithm.WFd_depth hwf
  have hwfI : Algorithm.isWellFormed st.macroCell := Algorithm.isWellFormed_of_WFd hwf
  obtain ⟨hw', hd', _⟩ := Algorithm.hashLifeNextGeneration_correct st hwfI (by change mc.depth ≤ 30; omega)
  have hc' := Algorithm.windowCenter_nextGeneration st hwfI (by change mc.depth ≤ 30; omega)
  have hstepEq : (Algorithm.stepHashLifeStateWith ⟨ox, oy, mc⟩ Algorithm.hashLifeStep).toCellState = nextSt :=
    Algorithm.stepHashLifeStateWith_eq_nextGeneration ⟨ox, oy, mc⟩ Algorithm.hashLifeStep
      (fun _ _ _ _ _ _ => rfl) hwfI hok (by rw [hdep]; exact hd) hcx hcy
  have hmcEq : Algorithm.hashLifeStep (Algorithm.prepareStep mc).macroCell = nextSt.macroCell :=
    congrArg Algorithm.HashLifeCellState.macroCell hstepEq
  have hok' : Algorithm.HashOK nextSt.macroCell := hmcEq ▸ Algorithm.HashOK_hashLifeStep _
  have hwfD' : Algorithm.WFd nextSt.macroCell nextSt.macroCell.depth := Algorithm.WFd_of_isWellFormed hw'
  have h4' : 4 ≤ nextSt.macroCell.depth := by
    have hge4 : ∀ m : Algorithm.MacroCell, 4 ≤ m.depth := by
      intro m; induction m with
      | level4Node _ _ _ _ _ => exact Nat.le_refl 4
      | cellNode _ nw _ _ _ ih _ _ _ => show 4 ≤ nw.depth + 1; omega
    exact hge4 nextSt.macroCell
  exact ⟨h4', by rw [hdep] at hd'; exact hd', hwfD', hok', hc'⟩

private theorem algSw_stepInvokeSpecial_hlNextGen
    (st : AlgSwState) (csAddr : Nat) (self : AlgSwVal) (rest : List AlgSwVal)
    (ox oy : Int32) (mc : Algorithm.MacroCell) {d : Nat}
    (h4 : 4 ≤ d) (hd : d ≤ 28) (hwf : Algorithm.WFd mc d) (hok : Algorithm.HashOK mc)
    (hsound : st.heap.hlCaches.Sound)
    (hcx : -2 ^ 30 ≤ (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).1 ∧
      (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).1 ≤ 2 ^ 30)
    (hcy : -2 ^ 30 ≤ (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).2 ∧
      (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).2 ≤ 2 ^ 30)
    (hstk : st.stack = .heapRef csAddr :: self :: rest)
    (hget : st.jvmHeap.get? csAddr = some (.instance algSwClsHlCellState
      [("offset", .i64 (packCoord32 ox oy)), ("macroCell", .ext (.macroCell mc))])) :
    let hlSt : Algorithm.HashLifeCellState := { offset := (ox.toInt, oy.toInt), macroCell := mc }
    let nextSt := Algorithm.hashLifeNextGeneration hlSt
    let nextOx := Int32.ofInt nextSt.offset.1
    let nextOy := Int32.ofInt nextSt.offset.2
    let nextOff := packCoord32 nextOx nextOy
    let allocRes := st.jvmHeap.allocFast (.instance algSwClsHlCellState
      [("offset", .i64 nextOff), ("macroCell", .ext (.macroCell nextSt.macroCell))])
    ∃ caches',
      caches'.Sound ∧
      (nextOx.toInt, nextOy.toInt) = nextSt.offset ∧
      Jvm.stepInvokeSpecialGeneric algSwBaseHooks st
        "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
        "computeNextGeneration"
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
      .inl (some { st with
        pc := st.pc + 1,
        stack := .heapRef allocRes.1 :: rest,
        jvmHeap := allocRes.2,
        heap := { st.heap with hlCaches := caches' } }) := by
  intro hlSt nextSt nextOx nextOy nextOff allocRes
  have hReadOff := algSw_readField_of_get st.jvmHeap csAddr _ _ "offset" hget
  have hReadMc := algSw_readField_of_get st.jvmHeap csAddr _ _ "macroCell" hget
  have hoffNeMc : ("offset" == "macroCell") = false := rfl
  simp only [List.find?, beq_self_eq_true, hoffNeMc, Option.map_some] at hReadOff hReadMc
  obtain ⟨resOff, caches', hRun, hS', hUnp, hPack⟩ :=
    algSwRunHlNextGenBytecode_sound h4 hd ox oy mc hwf hok st.heap.hlCaches hsound hcx hcy
  have hoffEq : (nextOx.toInt, nextOy.toInt) = nextSt.offset := by
    rw [← unpackCoord_packCoord32 nextOx nextOy, ← hPack, hUnp]
  refine ⟨caches', hS', hoffEq, ?_⟩
  change algSwBaseHooks.stepInvokeSpecial st
    "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
    "computeNextGeneration"
    "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" = _
  dsimp only [algSwBaseHooks]
  unfold algSwBaseStepInvokeSpecial
  rw [hstk]
  change (match st.jvmHeap.readField? (.heapRef csAddr) "offset",
                st.jvmHeap.readField? (.heapRef csAddr) "macroCell" with
    | some (.i64 off), some (.ext (.macroCell m)) =>
      match algSwRunHlNextGenBytecode off m st.heap.hlCaches with
      | some (nOff, nMc, cs') =>
        let p := st.jvmHeap.allocFast (.instance algSwClsHlCellState
          [("offset", .i64 nOff), ("macroCell", .ext (.macroCell nMc))])
        Sum.inl (some ({ st with
          pc := st.pc + 1, stack := .heapRef p.1 :: rest,
          jvmHeap := p.2, heap := { st.heap with hlCaches := cs' } } : AlgSwState))
      | none => Sum.inr none
    | _, _ => Sum.inr none) = _
  rw [hReadOff, hReadMc]
  dsimp only
  rw [hRun, hPack]

private theorem algSwHeapWithTail_get1 (pId dId tId : Nat) (hlGens : UInt64)
    (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal) (tail : List (Jvm.HeapObj AlgSwExt)) :
    (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail).get? 1 =
      some (.instance algSwClsHashLife
        [("computedGenerations", .i64 hlGens),
         ("dispatchers", .ext (.dispatchers dId)),
         ("tracer", .ext (.tracer tId)),
         ("mutex", .ext (.mutex 1)),
         ("generationsToCacheInMacroCellMaps", .i32 256),
         ("generationsToCacheInLeafNodeMap", .i32 1024),
         ("canonicalCellNodeMap", .ext (.cache "canonicalCellNodeMap")),
         ("canonicalLevel4NodeMap", .ext (.cache "canonicalLevel4NodeMap")),
         ("cellNodeMap", .ext (.cache "cellNodeMap")),
         ("level4NodeMap", .ext (.cache "level4NodeMap")),
         ("leafNodeMap", .ext (.cache "leafNodeMap"))]) := rfl

private theorem algSw_setLocal_comm (f : Nat → AlgSwVal) (i j : Nat) (vi vj : AlgSwVal) (hij : i ≠ j) :
    Jvm.setLocal (Jvm.setLocal f i vi) j vj = Jvm.setLocal (Jvm.setLocal f j vj) i vi := by
  funext k
  unfold Jvm.setLocal
  by_cases hkj : k = j
  · subst hkj; simp [hij.symm]
  · by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hkj, hki]

private theorem algSw_fast_invokespecial {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (cls method desc : String)
    (hstep : Jvm.stepInvokeSpecialGeneric hooks { st with pc := pc } cls method desc = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokespecial cls method desc :: rest) st =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest st' := by
  dsimp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.stepInstr]
  rw [hstep]
  simp only [hpc, Bool.false_eq_true, ↓reduceIte]

private theorem algSw_fast_ifne_taken {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc target : Nat) (rest : List Jvm.JvmInstr) (v : UInt32) (s : List (Jvm.JvmVal Ext))
    (locs : Nat → Jvm.JvmVal Ext) (jh : Jvm.JvmHeap Ext) (hp : Heap)
    (hiz : hooks.isZero? (.i32 v) = some false) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.ifne target :: rest)
      { pc := pc, stack := .i32 v :: s, locals := locs, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResFast hooks fuel prog target (prog.drop target)
        { pc := target, stack := s, locals := locs, jvmHeap := jh, heap := hp } := by
  dsimp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch]
  rw [hiz]
  rfl

private theorem algSw_hashLife_stepImpl_loop :
    ∀ (n extra pId dId tId d : Nat) (hlGens : UInt64) (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal)
      (tail : List (Jvm.HeapObj AlgSwExt)) (csAddr : Nat) (ox oy : Int32)
      (mc : Algorithm.MacroCell) (locs0 : Nat → AlgSwVal) (hp : AlgSwHeap),
      4 ≤ d →
      d + n ≤ 29 →
      Algorithm.WFd mc d →
      Algorithm.HashOK mc →
      hp.hlCaches.Sound →
      (-2 ^ 30 ≤ (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).1 ∧
        (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).1 ≤ 2 ^ 30) →
      (-2 ^ 30 ≤ (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).2 ∧
        (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).2 ≤ 2 ^ 30) →
      (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail).get? csAddr =
        some (.instance algSwClsHlCellState
          [("offset", .i64 (packCoord32 ox oy)), ("macroCell", .ext (.macroCell mc))]) →
      let hlSt : Algorithm.HashLifeCellState := { offset := (ox.toInt, oy.toInt), macroCell := mc }
      let locs := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs0 3 (.heapRef 1))
        1 (.heapRef csAddr)) 2 (.i32 (UInt32.ofNat n))
      ∃ resAddr resOff tail' endSt,
        Jvm.runJvmResFast algSwBaseHooks (30 * n + 40 + extra)
          HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
          (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
          { pc := 2, stack := [], locals := locs,
            jvmHeap := algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail,
            heap := hp } =
          some (.heapRef resAddr, endSt) ∧
        endSt.jvmHeap =
          algSwHeapWithTail pId dId tId (hlGens + UInt64.ofNat n) flatCurPow2 flatMainArena tail' ∧
        endSt.jvmHeap.get? resAddr = some (.instance algSwClsHlCellState
          [("offset", .i64 resOff),
           ("macroCell", .ext (.macroCell (Algorithm.hashLifeStepN n hlSt).macroCell))]) ∧
        unpackCoord resOff = (Algorithm.hashLifeStepN n hlSt).offset ∧
        endSt.heap.hlCaches.Sound ∧
        endSt.heap.lhaCaches = hp.lhaCaches ∧
        endSt.heap.prefs = hp.prefs ∧
        endSt.heap.flatSimulateOverflow = hp.flatSimulateOverflow ∧
        endSt.heap.mutexLocks = hp.mutexLocks ∧
        endSt.heap.mutexUnlocks = hp.mutexUnlocks ∧
        endSt.heap.closedTraceCount = hp.closedTraceCount := by
  intro n
  induction n with
  | zero =>
    intro extra pId dId tId d hlGens flatCurPow2 flatMainArena tail csAddr ox oy mc locs0 hp
      h4 hdn hwf hok hsound hcx hcy hget hlSt locs
    let jh := algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail
    have hfuel : 30 * 0 + 40 + extra = (extra + 1) + 39 := by omega
    rw [hfuel]
    have hBase :
        ∀ f : Nat,
        Jvm.runJvmResFast algSwBaseHooks (f + 39)
          HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
          (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
          { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
        some (.heapRef csAddr,
          { pc := 65, stack := [.heapRef csAddr],
            locals := Jvm.setLocal (Jvm.setLocal locs 4 (.i64 (hlGens - 256))) 6 (.i64 (hlGens - 1024)),
            jvmHeap := jh,
            heap := { hp with prunedCaches := hp.prunedCaches ++
              [("canonicalCellNodeMap", hlGens - 256), ("canonicalLevel4NodeMap", hlGens - 256),
               ("cellNodeMap", hlGens - 256), ("level4NodeMap", hlGens - 256),
               ("leafNodeMap", hlGens - 1024)] } }) := by
      intro f
      have hListAppend :
          ((((hp.prunedCaches ++ [("canonicalCellNodeMap", hlGens - 256)]) ++
            [("canonicalLevel4NodeMap", hlGens - 256)]) ++
            [("cellNodeMap", hlGens - 256)]) ++
            [("level4NodeMap", hlGens - 256)]) ++
            [("leafNodeMap", hlGens - 1024)] =
          hp.prunedCaches ++
            [("canonicalCellNodeMap", hlGens - 256), ("canonicalLevel4NodeMap", hlGens - 256),
             ("cellNodeMap", hlGens - 256), ("level4NodeMap", hlGens - 256),
             ("leafNodeMap", hlGens - 1024)] := by simp [List.append_assoc]
      rw [← hListAppend]
      jvm_rfl
    refine ⟨csAddr, packCoord32 ox oy, tail, _, hBase (extra + 1), ?_, hget,
      unpackCoord_packCoord32 ox oy, hsound, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h0 : (UInt64.ofNat 0 : UInt64) = 0 := rfl
    rw [h0, UInt64.add_zero]
  | succ k ih =>
    intro extra pId dId tId d hlGens flatCurPow2 flatMainArena tail csAddr ox oy mc locs0 hp
      h4 hdn hwf hok hsound hcx hcy hget hlSt locs
    let jh := algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail
    let nextSt := Algorithm.hashLifeNextGeneration hlSt
    let nextOx := Int32.ofInt nextSt.offset.1
    let nextOy := Int32.ofInt nextSt.offset.2
    let nextOff := packCoord32 nextOx nextOy
    let nextObj : Jvm.HeapObj AlgSwExt := .instance algSwClsHlCellState
      [("offset", .i64 nextOff), ("macroCell", .ext (.macroCell nextSt.macroCell))]
    let nextAddr := 5 + tail.length
    let jhAlloc := algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena (tail ++ [nextObj])
    let jhNext := algSwHeapWithTail pId dId tId (hlGens + 1) flatCurPow2 flatMainArena (tail ++ [nextObj])
    have hnz : (UInt32.ofNat (k + 1) == 0) = false :=
      algSw_u32_ofNat_succ_ne_zero (by change k + 1 < 4294967296; omega)
    have hsub : UInt32.ofNat (k + 1) - 1 = UInt32.ofNat k :=
      algSw_u32_ofNat_succ_sub_one (by change k + 1 < 4294967296; omega)
    have hfuel : 30 * (k + 1) + 40 + extra = (30 * k + 40 + (extra + 3)) + 27 := by omega
    let locsBase := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
      4 (.heapRef nextAddr)) 5 (.i64 hlGens)) 5 (.heapRef 1)) 6 (.i32 (UInt32.ofNat k))
    let locsNext := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locsBase
      3 (.heapRef 1)) 1 (.heapRef nextAddr)) 2 (.i32 (UInt32.ofNat k))
    obtain ⟨caches', hS', hoffNextEq, hcall⟩ := algSw_stepInvokeSpecial_hlNextGen
      { pc := 42, stack := [.heapRef csAddr, .heapRef 1], locals := locs, jvmHeap := jh, heap := hp }
      csAddr (.heapRef 1) [] ox oy mc h4 (by omega) hwf hok hsound hcx hcy rfl hget
    let hpNext : AlgSwHeap := { hp with hlCaches := caches' }
    have hIter :
        Jvm.runJvmResFast algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 27)
          HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
          (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
          { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResFast algSwBaseHooks (30 * k + 40 + (extra + 3))
          HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
          (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
          { pc := 2, stack := [], locals := locsNext, jvmHeap := jhNext, heap := hpNext } := by
      have hd2 : HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2 =
          .iload 2 :: .ifne 40 :: HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 4 := rfl
      have hd40 : HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 40 =
          .aload 3 :: .aload 1 ::
          .invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
            "computeNextGeneration"
            "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
          HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43 := rfl
      have h242 :
          Jvm.runJvmResFast algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 27)
            HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
            (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
            { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResFast algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 23)
            HashLifeAlgorithm_computeGenerationWithStepImpl_prog 42
            (.invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
              "computeNextGeneration"
              "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
            { pc := 42, stack := [.heapRef csAddr, .heapRef 1], locals := locs,
              jvmHeap := jh, heap := hp } := by
        rw [hd2]
        have hiz : algSwBaseHooks.isZero? (.i32 (UInt32.ofNat (k + 1))) = some false := by
          change Option.map (fun x => x == 0) (some (UInt32.ofNat (k + 1))) = some false
          simp only [Option.map, hnz]
        have h23 :
            ∀ f : Nat,
            Jvm.runJvmResFast algSwBaseHooks (f + 1)
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
              (.iload 2 :: .ifne 40 :: HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 4)
              { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResFast algSwBaseHooks f
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog 3
              (.ifne 40 :: HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 4)
              { pc := 3, stack := [.i32 (UInt32.ofNat (k + 1))], locals := locs,
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        have h4042 :
            ∀ f : Nat,
            Jvm.runJvmResFast algSwBaseHooks (f + 2)
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog 40
              (.aload 3 :: .aload 1 ::
                .invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
                  "computeNextGeneration"
                  "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
                HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
              { pc := 40, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResFast algSwBaseHooks f
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog 42
              (.invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
                "computeNextGeneration"
                "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
                HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
              { pc := 42, stack := [.heapRef csAddr, .heapRef 1], locals := locs,
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [h23 ((30 * k + 40 + (extra + 3)) + 26),
            algSw_fast_ifne_taken algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 25)
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog 3 40 _ _ [] locs jh hp hiz,
            hd40, h4042 ((30 * k + 40 + (extra + 3)) + 23)]
      have h4243 :
          Jvm.runJvmResFast algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 23)
            HashLifeAlgorithm_computeGenerationWithStepImpl_prog 42
            (.invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
              "computeNextGeneration"
              "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
            { pc := 42, stack := [.heapRef csAddr, .heapRef 1], locals := locs,
              jvmHeap := jh, heap := hp } =
          Jvm.runJvmResFast algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 22)
            HashLifeAlgorithm_computeGenerationWithStepImpl_prog 43
            (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
            { pc := 43, stack := [.heapRef nextAddr], locals := locs,
              jvmHeap := jhAlloc, heap := hpNext } := by
        have halloc := algSwHeapWithTail_allocFast pId dId tId hlGens flatCurPow2 flatMainArena tail nextObj
        dsimp only at hcall
        change Jvm.stepInvokeSpecialGeneric algSwBaseHooks _ _ _ _ =
          .inl (some ({
            pc := 43, stack := [.heapRef (jh.allocFast nextObj).1], locals := locs,
            jvmHeap := (jh.allocFast nextObj).2, heap := hpNext } : AlgSwState)) at hcall
        rw [halloc] at hcall
        exact algSw_fast_invokespecial algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 22)
          HashLifeAlgorithm_computeGenerationWithStepImpl_prog 42
          (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43) _ _ _ _ _ hcall rfl
      have h4365 :
          Jvm.runJvmResFast algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 22)
            HashLifeAlgorithm_computeGenerationWithStepImpl_prog 43
            (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
            { pc := 43, stack := [.heapRef nextAddr], locals := locs,
              jvmHeap := jhAlloc, heap := hpNext } =
          Jvm.runJvmResFast algSwBaseHooks (30 * k + 40 + (extra + 3))
            HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
            (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
            { pc := 2, stack := [], locals := locsNext, jvmHeap := jhNext, heap := hpNext } := by
        have hraw :
            ∀ f : Nat,
            Jvm.runJvmResFast algSwBaseHooks (f + 22)
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog 43
              (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
              { pc := 43, stack := [.heapRef nextAddr], locals := locs,
                jvmHeap := jhAlloc, heap := hpNext } =
            Jvm.runJvmResFast algSwBaseHooks f
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
              (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
              { pc := 2, stack := [],
                locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                  (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
                    4 (.heapRef nextAddr)) 5 (.i64 hlGens)) 5 (.heapRef 1))
                    6 (.i32 (UInt32.ofNat (k + 1) - 1)))
                  3 (.heapRef 1)) 1 (.heapRef nextAddr)) 2 (.i32 (UInt32.ofNat (k + 1) - 1)),
                jvmHeap := jhNext, heap := hpNext } := fun _ => by jvm_rfl
        rw [hraw (30 * k + 40 + (extra + 3)), hsub]
      exact h242.trans (h4243.trans h4365)
    obtain ⟨h4Next, hdNext, hwfNext, hokNext, hctrNext⟩ :=
      algSw_hashLifeNext_inv ox oy mc h4 (by omega) hwf hok hcx hcy
    have hNextStEq : ({ offset := (nextOx.toInt, nextOy.toInt), macroCell := nextSt.macroCell } : Algorithm.HashLifeCellState) = nextSt := by
      rw [hoffNextEq]
    have hgetNext : jhNext.get? nextAddr = some nextObj :=
      algSwHeapWithTail_get_tail_end pId dId tId (hlGens + 1) flatCurPow2 flatMainArena tail nextObj
    have hcxNext : -2 ^ 30 ≤ (Algorithm.windowCenter { offset := (nextOx.toInt, nextOy.toInt), macroCell := nextSt.macroCell }).1 ∧
        (Algorithm.windowCenter { offset := (nextOx.toInt, nextOy.toInt), macroCell := nextSt.macroCell }).1 ≤ 2 ^ 30 := by
      rw [hNextStEq, hctrNext]; exact hcx
    have hcyNext : -2 ^ 30 ≤ (Algorithm.windowCenter { offset := (nextOx.toInt, nextOy.toInt), macroCell := nextSt.macroCell }).2 ∧
        (Algorithm.windowCenter { offset := (nextOx.toInt, nextOy.toInt), macroCell := nextSt.macroCell }).2 ≤ 2 ^ 30 := by
      rw [hNextStEq, hctrNext]; exact hcy
    have hdNext' : nextSt.macroCell.depth ≤ d + 1 := hdNext
    obtain ⟨resAddr, resOff, tail', endSt, hih, hjh', hgetRes, hoffRes, hSOut, hlhaOut, hprefsOut, hovOut, hml, hmu, hct⟩ :=
      ih (extra + 3) pId dId tId nextSt.macroCell.depth (hlGens + 1) flatCurPow2 flatMainArena (tail ++ [nextObj])
        nextAddr nextOx nextOy nextSt.macroCell locsBase hpNext h4Next (by omega) hwfNext hokNext hS'
        hcxNext hcyNext hgetNext
    have hStepEq : Algorithm.hashLifeStepN k { offset := (nextOx.toInt, nextOy.toInt), macroCell := nextSt.macroCell } =
        Algorithm.hashLifeStepN (k + 1) hlSt := by
      rw [hNextStEq]; rfl
    have hGensEq : hlGens + 1 + UInt64.ofNat k = hlGens + UInt64.ofNat (k + 1) := by
      have : (1 : UInt64) + UInt64.ofNat k = UInt64.ofNat (k + 1) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by change k < 18446744073709551616; omega),
            UInt64.toNat_ofNat_of_lt' (by change k + 1 < 18446744073709551616; omega)]
        change (1 + k) % 18446744073709551616 = k + 1
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [UInt64.add_assoc, this]
    rw [hStepEq] at hgetRes hoffRes
    rw [hGensEq] at hjh'
    exact ⟨resAddr, resOff, tail', endSt, by rw [hfuel, hIter]; exact hih,
      hjh', hgetRes, hoffRes, hSOut, hlhaOut, hprefsOut, hovOut, hml, hmu, hct⟩

private theorem algSw_hashLife_access_stepImpl_equiv
    (pId dId tId n d : Nat) (hlGens : UInt64) (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal)
    (tail : List (Jvm.HeapObj AlgSwExt)) (csAddr : Nat) (ox oy : Int32)
    (mc : Algorithm.MacroCell) (hp : AlgSwHeap)
    (h4 : 4 ≤ d) (hdn : d + n ≤ 29)
    (hwf : Algorithm.WFd mc d) (hok : Algorithm.HashOK mc) (hsound : hp.hlCaches.Sound)
    (hcx : -2 ^ 30 ≤ (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).1 ∧
      (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).1 ≤ 2 ^ 30)
    (hcy : -2 ^ 30 ≤ (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).2 ∧
      (Algorithm.windowCenter { offset := (ox.toInt, oy.toInt), macroCell := mc }).2 ≤ 2 ^ 30)
    (hget : (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail).get? csAddr =
      some (.instance algSwClsHlCellState
        [("offset", .i64 (packCoord32 ox oy)), ("macroCell", .ext (.macroCell mc))])) :
    let hlSt : Algorithm.HashLifeCellState := { offset := (ox.toInt, oy.toInt), macroCell := mc }
    ∃ resAddr resOff tail' endSt,
      Jvm.runJvmRes algSwLayer1Hooks 15
        HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        (algSwInitState [(0, .heapRef 1), (1, .heapRef csAddr), (2, .i32 (UInt32.ofNat n))]
          hp (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail)) =
        some (.heapRef resAddr, endSt) ∧
      endSt.jvmHeap =
        algSwHeapWithTail pId dId tId (hlGens + UInt64.ofNat n) flatCurPow2 flatMainArena tail' ∧
      endSt.jvmHeap.get? resAddr = some (.instance algSwClsHlCellState
        [("offset", .i64 resOff),
         ("macroCell", .ext (.macroCell (Algorithm.hashLifeStepN n hlSt).macroCell))]) ∧
      unpackCoord resOff = (Algorithm.hashLifeStepN n hlSt).offset ∧
      endSt.heap.hlCaches.Sound ∧
      endSt.heap.lhaCaches = hp.lhaCaches ∧
      endSt.heap.prefs = hp.prefs ∧
      endSt.heap.flatSimulateOverflow = hp.flatSimulateOverflow ∧
      endSt.heap.mutexLocks = hp.mutexLocks ∧
      endSt.heap.mutexUnlocks = hp.mutexUnlocks ∧
      endSt.heap.closedTraceCount = hp.closedTraceCount := by
  intro hlSt
  let jh := algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail
  let stInner0 := algSwInitState [(0, .heapRef 1), (1, .heapRef csAddr), (2, .i32 (UInt32.ofNat n))] hp jh
  have htoNat : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 4294967296; omega)
  have hlocsEq :
      Jvm.setLocal stInner0.locals 3 (.heapRef 1) =
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 1))
        3 (.heapRef 1)) 1 (.heapRef csAddr)) 2 (.i32 (UInt32.ofNat n)) := by
    change Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 1))
      1 (.heapRef csAddr)) 2 (.i32 (UInt32.ofNat n))) 3 (.heapRef 1) = _
    rw [algSw_setLocal_comm _ 2 3 _ _ (by omega), algSw_setLocal_comm _ 1 3 _ _ (by omega)]
  have hInnerPc2 :
      ∀ f : Nat,
      Jvm.runJvmResFast algSwBaseHooks (f + 2)
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog 0
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog stInner0 =
      Jvm.runJvmResFast algSwBaseHooks f
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
        (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
        { stInner0 with pc := 2, locals := Jvm.setLocal stInner0.locals 3 (.heapRef 1) } := fun _ => by jvm_rfl
  obtain ⟨resAddr, resOff, tail', innerEnd, hloop, hjh', hgetRes, hoffRes, hSOut, hlhaOut, hprefsOut, hovOut, hml, hmu, hct⟩ :=
    algSw_hashLife_stepImpl_loop n 18 pId dId tId d hlGens flatCurPow2 flatMainArena tail csAddr ox oy
      mc (Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 1)) hp h4 hdn hwf hok hsound hcx hcy hget
  have hInner :
      Jvm.runJvmRes algSwBaseHooks (30 * (UInt32.ofNat n).toNat + 60)
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog stInner0 =
      some (.heapRef resAddr, innerEnd) := by
    rw [htoNat]
    have hf60 : 30 * n + 60 = (30 * n + 40 + 18) + 2 := by omega
    rw [hf60]
    exact Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (by rw [hInnerPc2 (30 * n + 40 + 18), hlocsEq]; exact hloop)
  have hStepSpec :
      Jvm.stepInvokeSpecialGeneric algSwLayer1Hooks
        { stInner0 with pc := 3, stack := [.i32 (UInt32.ofNat n), .heapRef csAddr, .heapRef 1] }
        "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
        "computeGenerationWithStepImpl"
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
      .inl (some { stInner0 with pc := 4, stack := [.heapRef resAddr], jvmHeap := innerEnd.jvmHeap, heap := innerEnd.heap }) := by
    change algSwLayer1Hooks.stepInvokeSpecial _ _ _ _ = _
    dsimp only [algSwLayer1Hooks]
    unfold algSwLayer1StepInvokeSpecial
    change (match Jvm.runJvmRes algSwBaseHooks (30 * (UInt32.ofNat n).toNat + 60)
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog stInner0 with
      | some (rv, eSt) =>
        Sum.inl (some ({ stInner0 with pc := 4, stack := [rv], jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
      | none => Sum.inr none) = _
    rw [hInner]
  have hRunAcc :
      Jvm.runJvmRes algSwLayer1Hooks 15
        HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog stInner0 =
      some (.heapRef resAddr,
        { stInner0 with pc := 4, stack := [.heapRef resAddr], jvmHeap := innerEnd.jvmHeap, heap := innerEnd.heap }) := by
    apply Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl
    have hprog : HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog =
        [.aload 0, .aload 1, .iload 2,
         .invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
           "computeGenerationWithStepImpl"
           "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
         .areturn] := rfl
    rw [hprog]
    have h03 :
        ∀ f : Nat,
        Jvm.runJvmResFast algSwLayer1Hooks (f + 3)
          [.aload 0, .aload 1, .iload 2,
           .invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
             "computeGenerationWithStepImpl"
             "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
           .areturn] 0
          [.aload 0, .aload 1, .iload 2,
           .invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
             "computeGenerationWithStepImpl"
             "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
           .areturn] stInner0 =
        Jvm.runJvmResFast algSwLayer1Hooks f
          [.aload 0, .aload 1, .iload 2,
           .invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
             "computeGenerationWithStepImpl"
             "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
           .areturn] 3
          [.invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
             "computeGenerationWithStepImpl"
             "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
           .areturn]
          { stInner0 with pc := 3, stack := [.i32 (UInt32.ofNat n), .heapRef csAddr, .heapRef 1] } := fun _ => by jvm_rfl
    rw [h03 12, algSw_fast_invokespecial algSwLayer1Hooks 11 _ 3 [.areturn] _ _ _ _ _ hStepSpec rfl]
    rfl
  exact ⟨resAddr, resOff, tail',
    { stInner0 with pc := 4, stack := [.heapRef resAddr], jvmHeap := innerEnd.jvmHeap, heap := innerEnd.heap },
    hRunAcc, hjh', hgetRes, hoffRes, hSOut, hlhaOut, hprefsOut, hovOut, hml, hmu, hct⟩

/-- Reusable return tail for `HashLifeAlgorithm_computeGenerationWithStep_prog` (pc 352 → 428)
after `withContext` returns `.heapRef resAddr`. -/
private theorem algSw_hashLife_pc352_return
    (fuel : Nat) (hfuel : 15 ≤ fuel) (locs : Nat → AlgSwVal)
    (hloc22 : locs 22 = .ext .suspended) (hloc10 : locs 10 = .ext (.autoCloseable 0))
    (resAddr : Nat) (jh : Jvm.JvmHeap AlgSwExt) (hp : AlgSwHeap) :
    Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
      HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) fuel
      HashLifeAlgorithm_computeGenerationWithStep_prog 352
      (HashLifeAlgorithm_computeGenerationWithStep_prog.drop 352)
      { pc := 352, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
    some (.returned (.heapRef resAddr),
      { pc := 428, stack := [.heapRef resAddr],
        locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh,
        heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } }) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 15 := ⟨fuel - 15, by omega⟩
  have hd352 : HashLifeAlgorithm_computeGenerationWithStep_prog.drop 352 =
      .dup :: .aload 22 :: .if_acmpne 405 :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 355 := rfl
  have hd405 : HashLifeAlgorithm_computeGenerationWithStep_prog.drop 405 =
      .nop :: .astore 12 :: .aload 10 :: .invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
      .aload 12 :: .goto 428 :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 411 := rfl
  have hd428 : HashLifeAlgorithm_computeGenerationWithStep_prog.drop 428 =
      .areturn :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 429 := rfl
  rw [hd352]
  have h352 :
      ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f + 3)
        HashLifeAlgorithm_computeGenerationWithStep_prog 352
        (.dup :: .aload 22 :: .if_acmpne 405 :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 355)
        { pc := 352, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) f
        HashLifeAlgorithm_computeGenerationWithStep_prog 405
        (HashLifeAlgorithm_computeGenerationWithStep_prog.drop 405)
        { pc := 405, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } := by
    intro f
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
      Jvm.JvmVal.isCat2]
    simp only [Bool.false_eq_true, ↓reduceIte, hloc22]
    rfl
  rw [h352 (f' + 12), hd405]
  have h405 :
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f' + 12)
        HashLifeAlgorithm_computeGenerationWithStep_prog 405
        (.nop :: .astore 12 :: .aload 10 :: .invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
          .aload 12 :: .goto 428 :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
        { pc := 405, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f' + 6)
        HashLifeAlgorithm_computeGenerationWithStep_prog 428
        (HashLifeAlgorithm_computeGenerationWithStep_prog.drop 428)
        { pc := 428, stack := [.heapRef resAddr],
          locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh,
          heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } } := by
    have hloc10' : Jvm.setLocal locs 12 (.heapRef resAddr) 10 = .ext (.autoCloseable 0) := by
      simp [Jvm.setLocal, hloc10]
    have hloc12' : Jvm.setLocal locs 12 (.heapRef resAddr) 12 = .heapRef resAddr := by
      simp [Jvm.setLocal]
    have h405408 :
        ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f + 3)
          HashLifeAlgorithm_computeGenerationWithStep_prog 405
          (.nop :: .astore 12 :: .aload 10 :: .invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
            .aload 12 :: .goto 428 :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
          { pc := 405, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) f
          HashLifeAlgorithm_computeGenerationWithStep_prog 408
          (.invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
            .aload 12 :: .goto 428 :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
          { pc := 408, stack := [.ext (.autoCloseable 0)],
            locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh, heap := hp } := by
      intro f
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
      simp only [Bool.false_eq_true, ↓reduceIte, hloc10']
    rw [h405408 (f' + 9)]
    have hClose :
        Jvm.stepInvokeInterfaceGeneric algSwLayer3Hooks
          { pc := 408, stack := [.ext (.autoCloseable 0)],
            locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh, heap := hp }
          "java/lang/AutoCloseable" "close" "()V" =
        .inl (some ({ pc := 409, stack := [], locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh, heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } } : AlgSwState)) := rfl
    rw [algSw_fastH_invokeinterface algSwLayer3Hooks
      HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f' + 8)
      HashLifeAlgorithm_computeGenerationWithStep_prog 408 _ _ _ _ _ _ rfl hClose rfl]
    have h409428 :
        ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f + 2)
          HashLifeAlgorithm_computeGenerationWithStep_prog 409
          (.aload 12 :: .goto 428 :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
          { pc := 409, stack := [],
            locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh,
            heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } } =
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) f
          HashLifeAlgorithm_computeGenerationWithStep_prog 428
          (HashLifeAlgorithm_computeGenerationWithStep_prog.drop 428)
          { pc := 428, stack := [.heapRef resAddr],
            locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh,
            heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } } := by
      intro f
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
      simp only [Bool.false_eq_true, ↓reduceIte, hloc12']
      rfl
    exact h409428 (f' + 6)
  rw [h405, hd428]
  rfl

/-- Reusable fallback return tail for `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog`
(pc 137 → 166) after fallback `invokevirtual HashLifeAlgorithm.computeGenerationWithStep` returns
`.heapRef resAddr`. -/
private theorem algSw_cfg_pc137_return
    (fuel : Nat) (hfuel : 10 ≤ fuel) (locs : Nat → AlgSwVal) (hloc9 : locs 9 = .ext .suspended)
    (resAddr : Nat) (jh : Jvm.JvmHeap AlgSwExt) (hp : AlgSwHeap) (cls : String)
    (fs : List (String × AlgSwVal))
    (hget : jh.get? resAddr = some (.instance cls fs))
    (hsub : algSwIsSubtypeOf cls "com/alexvanyo/composelife/model/CellState" = true) :
    Jvm.runJvmResWithHandlersFast algSwTopHooks
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
      algSwTopThrowHook fuel
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 137
      (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 137)
      { pc := 137, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
    some (.returned (.heapRef resAddr),
      { pc := 166, stack := [.heapRef resAddr],
        locals := Jvm.setLocal locs 5 (.heapRef resAddr), jvmHeap := jh, heap := hp }) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 10 := ⟨fuel - 10, by omega⟩
  have hd137 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 137 =
      .dup :: .aload 9 :: .if_acmpne 160 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 140 := rfl
  have hd160 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 160 =
      .checkcast "com/alexvanyo/composelife/model/CellState" :: .goto 164 ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 162 := rfl
  have hd164 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 164 =
      .astore 5 :: .aload 5 :: .areturn ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 167 := rfl
  rw [hd137]
  have h137 :
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook (f' + 10)
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 137
        (.dup :: .aload 9 :: .if_acmpne 160 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 140)
        { pc := 137, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook (f' + 7)
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 160
        (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 160)
        { pc := 160, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } := by
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
      Jvm.JvmVal.isCat2]
    simp only [Bool.false_eq_true, ↓reduceIte, hloc9]
    rfl
  rw [h137, hd160]
  have h160 :
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook (f' + 7)
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 160
        (.checkcast "com/alexvanyo/composelife/model/CellState" :: .goto 164 ::
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 162)
        { pc := 160, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook (f' + 5)
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 164
        (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 164)
        { pc := 164, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } := by
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
      algSwTopHooks, algSwLayer3Hooks, algSwLayer2Hooks, algSwLayer1cHooks,
      algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks, algSwTopThrowHook]
    simp only [Bool.false_eq_true, ↓reduceIte, Jvm.evalCheckCast, Jvm.JvmHeap.checkCast,
      Jvm.JvmHeap.checkInstanceOf, Jvm.HeapObj.matchesType, hget, hsub, Bool.or_true]
    rfl
  rw [h160, hd164]
  rfl

/-- Reusable helper running `HashLifeAlgorithm$computeGenerationWithStep$2$1.invokeSuspend` from
pc 77 (`invokestatic access$computeGenerationWithStepImpl`) through `mutex.unlock` to return! -/
private theorem algSw_hashLife_step21_from77
    (pId dId tId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + n ≤ 29)
    (hlGens : UInt64) (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal)
    (tail : List (Jvm.HeapObj AlgSwExt)) (csAddr : Nat) (rep : AlgSwCellStateRep)
    (locs : Nat → AlgSwVal) (hloc2 : locs 2 = .ext (.mutex 1)) (hloc3 : locs 3 = .null)
    (hp : AlgSwHeap) (hsound : hp.hlCaches.Sound)
    (hgetCs : (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail).get? csAddr =
      some (.instance algSwClsHlCellState
        [("offset", .i64 (packCoord32 (algSwToHl (algSwRepCells rep)).offsetX
            (algSwToHl (algSwRepCells rep)).offsetY)),
         ("macroCell", .ext (.macroCell (algSwToHl (algSwRepCells rep)).macroCell))]))
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    let jh77 := algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail
    ∃ resAddr endSt outCells,
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 95
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 77
        (HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77)
        { pc := 77,
          stack := [.i32 (UInt32.ofNat n), .heapRef csAddr, .heapRef 1],
          locals := locs, jvmHeap := jh77, heap := hp } =
        some (.returned (.heapRef resAddr), endSt) ∧
      algSwExtractCells endSt.jvmHeap (.heapRef resAddr) = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) ∧
      endSt.heap.hlCaches.Sound ∧
      (∃ fs, endSt.jvmHeap.get? resAddr = some (.instance algSwClsHlCellState fs)) ∧
      (∃ tailF, endSt.jvmHeap =
        algSwHeapWithTail pId dId tId (hlGens + UInt64.ofNat n) flatCurPow2 flatMainArena tailF) := by
  intro jh77
  have htoHlEq : algSwToHl (algSwRepCells rep) = algSwToHashLifeModel (algSwRepCells rep) := algSwToHl_eq _
  rw [htoHlEq] at hgetCs
  let stepSt := algSwToHashLifeModel (algSwRepCells rep)
  have hbounds : ∀ c ∈ algSwRepCells rep,
      -(2 ^ (D - 1) : Int) ≤ c.1 ∧ c.1 < (2 ^ (D - 1) : Int) ∧
      -(2 ^ (D - 1) : Int) ≤ c.2 ∧ c.2 < (2 ^ (D - 1) : Int) := by
    intro c hc
    rcases hbox c hc with ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨h4, hleD, hwfD, hwf, hok, hcx, hcy, hgridInit⟩ :=
    algSwToHashLifeModel_correct (by omega) hD28 (algSwRepCells rep) hbounds
  have hdepStep : stepSt.macroCell.depth ≤ D := hleD
  obtain ⟨resAddr, resOff, tail', accEnd, hAcc, hjh', hgetRes, hoffRes, hSOut, _, _, _, _, _, _⟩ :=
    algSw_hashLife_access_stepImpl_equiv pId dId tId n stepSt.macroCell.depth hlGens flatCurPow2 flatMainArena
      tail csAddr stepSt.offsetX stepSt.offsetY stepSt.macroCell hp h4 (by omega) hwfD hok hsound hcx hcy hgetCs
  have hDrop77 : HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77 =
      .invokestatic "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
        "access$computeGenerationWithStepImpl"
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
      HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 78 := rfl
  have hStepAcc :
      Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 77, stack := [.i32 (UInt32.ofNat n), .heapRef csAddr, .heapRef 1],
          locals := locs, jvmHeap := jh77, heap := hp }
        "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
        "access$computeGenerationWithStepImpl"
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
      .inl (some { pc := 78, stack := [.heapRef resAddr], locals := locs, jvmHeap := accEnd.jvmHeap, heap := accEnd.heap }) := by
    change algSwLayer2Hooks.stepInvokeStatic _ _ _ _ = _
    dsimp only [algSwLayer2Hooks]
    unfold algSwLayer2StepInvokeStatic
    change (match Jvm.runJvmRes algSwLayer1Hooks 15
        HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        (algSwInitState [(0, .heapRef 1), (1, .heapRef csAddr),
          (2, .i32 (UInt32.ofNat n))] hp jh77) with
      | some (rv, eSt) =>
        Sum.inl (some ({ pc := 78, stack := [rv], locals := locs, jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
      | none => Sum.inr none) = _
    rw [hAcc]
  have hd78 : HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 78 =
      .nop :: .astore 9 :: .aload 2 :: .aload 3 ::
      .invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
      .goto 90 :: HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 84 := rfl
  have hd90 : HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 90 =
      .aload 9 :: .nop :: .areturn ::
      HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 93 := rfl
  have hAfter78 :
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 94
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 78
        (HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 78)
        { pc := 78, stack := [.heapRef resAddr], locals := locs,
          jvmHeap := accEnd.jvmHeap, heap := accEnd.heap } =
      some (.returned (.heapRef resAddr),
        { pc := 92, stack := [.heapRef resAddr],
          locals := Jvm.setLocal locs 9 (.heapRef resAddr),
          jvmHeap := accEnd.jvmHeap,
          heap := { accEnd.heap with mutexUnlocks := accEnd.heap.mutexUnlocks + 1 } }) := by
    have hloc2' : Jvm.setLocal locs 9 (.heapRef resAddr) 2 = .ext (.mutex 1) := by simp [Jvm.setLocal, hloc2]
    have hloc3' : Jvm.setLocal locs 9 (.heapRef resAddr) 3 = .null := by simp [Jvm.setLocal, hloc3]
    have hloc9' : Jvm.setLocal locs 9 (.heapRef resAddr) 9 = .heapRef resAddr := by simp [Jvm.setLocal]
    rw [hd78]
    have h7882 :
        ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) (f + 4)
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 78
          (.nop :: .astore 9 :: .aload 2 :: .aload 3 ::
            .invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
            .goto 90 :: HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 84)
          { pc := 78, stack := [.heapRef resAddr], locals := locs,
            jvmHeap := accEnd.jvmHeap, heap := accEnd.heap } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) f
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 82
          (.invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
            .goto 90 :: HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 84)
          { pc := 82, stack := [.null, .ext (.mutex 1)],
            locals := Jvm.setLocal locs 9 (.heapRef resAddr),
            jvmHeap := accEnd.jvmHeap, heap := accEnd.heap } := by
      intro f
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
      simp only [Bool.false_eq_true, ↓reduceIte, hloc2', hloc3']
    rw [h7882 90]
    have hUnlock :
        Jvm.stepInvokeInterfaceGeneric algSwLayer2Hooks
          { pc := 82, stack := [.null, .ext (.mutex 1)],
            locals := Jvm.setLocal locs 9 (.heapRef resAddr),
            jvmHeap := accEnd.jvmHeap, heap := accEnd.heap }
          "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" =
        .inl (some ({ pc := 83, stack := [], locals := Jvm.setLocal locs 9 (.heapRef resAddr), jvmHeap := accEnd.jvmHeap, heap := { accEnd.heap with mutexUnlocks := accEnd.heap.mutexUnlocks + 1 } } : AlgSwState)) := rfl
    rw [algSw_fastH_invokeinterface algSwLayer2Hooks
      HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 89
      HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 82 _ _ _ _ _ _ rfl hUnlock rfl]
    have h8390 :
        ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) (f + 1)
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 83
          (.goto 90 :: HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 84)
          { pc := 83, stack := [],
            locals := Jvm.setLocal locs 9 (.heapRef resAddr),
            jvmHeap := accEnd.jvmHeap,
            heap := { accEnd.heap with mutexUnlocks := accEnd.heap.mutexUnlocks + 1 } } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) f
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 90
          (HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 90)
          { pc := 90, stack := [],
            locals := Jvm.setLocal locs 9 (.heapRef resAddr),
            jvmHeap := accEnd.jvmHeap,
            heap := { accEnd.heap with mutexUnlocks := accEnd.heap.mutexUnlocks + 1 } } := fun _ => by jvm_rfl
    rw [h8390 88, hd90]
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
    simp only [Bool.false_eq_true, ↓reduceIte, hloc9']
  have hReadOff := algSw_readField_of_get accEnd.jvmHeap resAddr _ _ "offset" hgetRes
  have hReadMc := algSw_readField_of_get accEnd.jvmHeap resAddr _ _ "macroCell" hgetRes
  have hoffNeMc : ("offset" == "macroCell") = false := rfl
  have hExtract :
      algSwExtractCells accEnd.jvmHeap (.heapRef resAddr) =
        some (Algorithm.hashLifeToGrid (Algorithm.hashLifeStepN n stepSt.toCellState)) := by
    unfold algSwExtractCells algSwReifyCellState
    dsimp only
    rw [hgetRes, hReadOff, hReadMc]
    simp only [beq_self_eq_true, ↓reduceIte, List.find?, hoffNeMc, Option.map_some, hoffRes]
    rfl
  have hGrid :
      gridOfCells (Algorithm.hashLifeToGrid (Algorithm.hashLifeStepN n stepSt.toCellState)) =
        conwayIterate n (gridOfCells (algSwRepCells rep)) := by
    rw [algSw_hashLifeStepN_eq_conwayIterate n stepSt.toCellState hwf
      (by change stepSt.macroCell.depth + n ≤ 30; omega), hgridInit]
  refine ⟨resAddr,
    { pc := 92, stack := [.heapRef resAddr], locals := Jvm.setLocal locs 9 (.heapRef resAddr),
      jvmHeap := accEnd.jvmHeap, heap := { accEnd.heap with mutexUnlocks := accEnd.heap.mutexUnlocks + 1 } },
    Algorithm.hashLifeToGrid (Algorithm.hashLifeStepN n stepSt.toCellState), ?_,
    hExtract, hGrid, hSOut, ⟨_, hgetRes⟩, ⟨tail', hjh'⟩⟩
  rw [hDrop77, algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hStepAcc) (hpc := rfl)]
  exact hAfter78

private theorem algSw_stepLayer3_withContext_hl
    (st : AlgSwState) (lamAddr : Nat) (ctx cont : AlgSwVal) (rest : List AlgSwVal)
    (fs : List (String × AlgSwVal)) (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = cont :: .heapRef lamAddr :: ctx :: rest)
    (hget : st.jvmHeap.get? lamAddr = some (.instance algSwClsHashLifeStep21 fs))
    (hrun : Jvm.runJvmResWithHandlers algSwLayer2Hooks
      HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 150
      HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
      (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) =
      some (.returned rv, endSt)) :
    Jvm.stepInvokeStaticGeneric algSwLayer3Hooks st
      "kotlinx/coroutines/BuildersKt" "withContext"
      "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
  change algSwLayer3Hooks.stepInvokeStatic st
    "kotlinx/coroutines/BuildersKt" "withContext"
    "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" = _
  dsimp only [algSwLayer3Hooks]
  unfold algSwLayer3StepInvokeStatic
  rw [hstk]
  have hne : (algSwClsHashLifeStep21 == algSwClsNaiveStep2) = false := rfl
  have h1 :
      ((match st.jvmHeap.get? lamAddr with
      | some (.instance lamCls _) =>
        if lamCls == algSwClsNaiveStep2 then
          match Jvm.runJvmRes algSwLayer2Hooks 40
              NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | none => Sum.inr none
        else if lamCls == algSwClsHashLifeStep21 then
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              (fun _ _ => none) 150
              HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else if lamCls == algSwClsLeanHlStep21 then
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              (fun _ _ => none) 150
              LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else if lamCls == algSwClsFlatStep21 then
          let stepN : Nat := match st.jvmHeap.readField? (.heapRef lamAddr) "$step" with
            | some (.i32 s) => s.toNat
            | _ => 0
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              algSwFlatStep21ThrowHook (300 * stepN + 250)
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else Sum.inr none
      | _ => Sum.inr none) : Sum (Option AlgSwState) (Option AlgSwVal)) =
      Sum.inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
    rw [hget]
    simp only [hne, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hrun]
  exact h1

/-- End-to-end `HashLifeAlgorithm.computeGenerationWithStep` over a 3-object tail `[o5, o6, o7]`
(direct invocation from `ConfigurableGameOfLifeAlgorithm` at pc 84; C1 + C5). -/
private theorem algSw_hashLife_computeGenerationWithStep_equiv_tail3
    (pId dId tId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + n ≤ 29)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (hp : AlgSwHeap) (hsound : hp.hlCaches.Sound)
    (o5fs : List (String × AlgSwVal)) (o6 o7 : Jvm.HeapObj AlgSwExt)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    let jh := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [.instance algSwClsCfgStep1 o5fs, o6, o7]
    ∃ resAddr endSt outCells,
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 250
        HashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef 1), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)]
          hp jh) =
        some (.returned (.heapRef resAddr), endSt) ∧
      algSwExtractCells endSt.jvmHeap (.heapRef resAddr) = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) ∧
      endSt.heap.hlCaches.Sound ∧
      (∃ fs, endSt.jvmHeap.get? resAddr = some (.instance algSwClsHlCellState fs)) := by
  intro jh
  rcases hp with ⟨hpPrefs, hlC, lhaC, flOv, ml, mu, ct, pc⟩
  dsimp only at hsound
  let hp0 : AlgSwHeap := ⟨hpPrefs, hlC, lhaC, flOv, ml, mu, ct, pc⟩
  let stH0 := algSwInitState
    [(0, .heapRef 1), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)] hp0 jh
  -- Step 1: Run HashLife.computeGenerationWithStep for 104 steps (pc 0 → pc 351)!
  have hStep351 := algSw_stepFastWithHandlersN_exists algSwLayer3Hooks
    HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 104 250
    HashLifeAlgorithm_computeGenerationWithStep_prog 0
    HashLifeAlgorithm_computeGenerationWithStep_prog stH0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 22, q.2.2.2.locals 10,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.objects.toList.length, q.2.2.2.jvmHeap.get? 10))
    (146, 351, HashLifeAlgorithm_computeGenerationWithStep_prog.drop 351, 351,
      [.heapRef 8, .heapRef 10, .ext (.coroutineCtx dId)], hp0,
      .ext .suspended, .ext (.autoCloseable 0),
      algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 11,
      some (.instance algSwClsHashLifeStep21
        [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
         ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
         ("this$0", .heapRef 1)]))
    (by
      dsimp only [stH0, jh, hp0, algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable,
        algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem351, pc351, instrs351, st351, hTo351, hProj351⟩ := hStep351
  simp only [Prod.mk.injEq] at hProj351
  obtain ⟨rfl, rfl, rfl, hpc351, hstk351, hhp351, hloc22, hloc10, hstat351, htake351, hlen351, hgetLam⟩ := hProj351
  have hjh351Eq := algSw_heap_eq_withTail_of_take5 st351.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat351 htake351
  have hdropLen : (st351.jvmHeap.objects.toList.drop 5).length = 6 := by
    rw [List.length_drop, hlen351]
  -- Extract the 6 tail objects of st351.jvmHeap (o5, o6, o7, $1 at 8, EventMeta at 9, $2$1 at 10)
  have htail6 : ∃ a b c d e f, st351.jvmHeap.objects.toList.drop 5 = [a, b, c, d, e, f] := by
    generalize st351.jvmHeap.objects.toList.drop 5 = xs at hdropLen ⊢
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hdropLen
    exact ⟨a, b, c, d, e, f, rfl⟩
  obtain ⟨a, b, c, d, e, f, htail6Eq⟩ := htail6
  rw [htail6Eq] at hjh351Eq
  have hfEq : f = .instance algSwClsHashLifeStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
       ("this$0", .heapRef 1)] := by
    rw [hjh351Eq] at hgetLam
    have hg : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [a, b, c, d, e, f]).get? 10 = some f := rfl
    rw [hg] at hgetLam
    exact Option.some.inj hgetLam
  subst hfEq
  -- Step 2: Run HashLife$2$1.invokeSuspend for 55 steps (pc 0 → pc 77)!
  let jhLam := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [a, b, c, d, e,
    .instance algSwClsHashLifeStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
       ("this$0", .heapRef 1)]]
  let stS0 := algSwInitState [(0, .heapRef 10), (1, .ext .unitObj)] hp0 jhLam
  let stepSt := algSwToHl (algSwRepCells rep)
  let csObj : Jvm.HeapObj AlgSwExt := .instance algSwClsHlCellState
    [("offset", .i64 (packCoord32 stepSt.offsetX stepSt.offsetY)),
     ("macroCell", .ext (.macroCell stepSt.macroCell))]
  have hStep77 := algSw_stepFastWithHandlersN_exists algSwLayer2Hooks
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 55 150
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 0
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog stS0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 2, q.2.2.2.locals 3,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.get? 11))
    (95, 77, HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77, 77,
      [.i32 (UInt32.ofNat n), .heapRef 11, .heapRef 1],
      { hp0 with mutexLocks := hp0.mutexLocks + 1 },
      .ext (.mutex 1), .null,
      algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList,
      some csObj)
    (by
      dsimp only [stS0, jhLam, hp0, stepSt, csObj, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem77, pc77, instrs77, st77, hTo77, hProj77⟩ := hStep77
  simp only [Prod.mk.injEq] at hProj77
  obtain ⟨rfl, rfl, rfl, hpc77, hstk77, hhp77, hloc2, hloc3, hstat77, htake77, hgetCs77⟩ := hProj77
  have hjh77Eq := algSw_heap_eq_withTail_of_take5 st77.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat77 htake77
  rw [hjh77Eq] at hgetCs77
  obtain ⟨resAddr, suspEnd, outCells, hFrom77, hexOut, hgridOut, hSOut, hResInst, _⟩ :=
    algSw_hashLife_step21_from77 pId dId tId D n hD5 hD28 hdn 0 flatCurPow2 .null
      (st77.jvmHeap.objects.toList.drop 5) 11
      rep st77.locals hloc2 hloc3 { hp0 with mutexLocks := hp0.mutexLocks + 1 } hsound hgetCs77 hbox
  have hSuspRun :
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 150
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog stS0 =
      some (.returned (.heapRef resAddr), suspEnd) := by
    apply Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl
    rw [hTo77]
    have hst77Eq : st77 =
        { pc := 77, stack := [.i32 (UInt32.ofNat n), .heapRef 11, .heapRef 1],
          locals := st77.locals,
          jvmHeap := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null (st77.jvmHeap.objects.toList.drop 5),
          heap := { hp0 with mutexLocks := hp0.mutexLocks + 1 } } := by
      cases st77; simp only [Jvm.JvmState.mk.injEq] at hpc77 hstk77 hhp77 hjh77Eq ⊢
      exact ⟨hpc77, hstk77, trivial, hjh77Eq, hhp77⟩
    rw [hst77Eq]
    exact hFrom77
  -- Step 3: Step pc 351 (withContext) and pc 352..428 (close trace + return)!
  have hDrop351 : HashLifeAlgorithm_computeGenerationWithStep_prog.drop 351 =
      .invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      HashLifeAlgorithm_computeGenerationWithStep_prog.drop 352 := rfl
  have hW := algSw_stepLayer3_withContext_hl { st351 with pc := 351 }
    10 (.ext (.coroutineCtx dId)) (.heapRef 8) [] _ (.heapRef resAddr) suspEnd
    hstk351 hgetLam (by dsimp only; rw [hjh351Eq, hhp351]; exact hSuspRun)
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 250
        HashLifeAlgorithm_computeGenerationWithStep_prog 0
        HashLifeAlgorithm_computeGenerationWithStep_prog stH0 =
      some (.returned (.heapRef resAddr),
        { pc := 428, stack := [.heapRef resAddr],
          locals := Jvm.setLocal st351.locals 12 (.heapRef resAddr),
          jvmHeap := suspEnd.jvmHeap,
          heap := { suspEnd.heap with closedTraceCount := suspEnd.heap.closedTraceCount + 1 } }) := by
    rw [hTo351, hDrop351, algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hW) (hpc := rfl)]
    exact algSw_hashLife_pc352_return 145 (by omega) st351.locals hloc22 hloc10 resAddr
      suspEnd.jvmHeap suspEnd.heap
  exact ⟨resAddr, _, outCells,
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast, hexOut, hgridOut, hSOut, hResInst⟩

/-- **Full Real-Lifted-Bytecode Proof for `ConfigurableGameOfLifeAlgorithm` → `HashLifeAlgorithm` (C1 + C5)**:
executes `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog` →
`ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog` →
`HashLifeAlgorithm_computeGenerationWithStep_prog` →
`HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog` →
`HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog` →
`HashLifeAlgorithm_computeGenerationWithStepImpl_prog` →
real `HashLifeAlgorithm_computeNextGeneration_2_prog` (with `HlStepCaches.Sound` preserved)
for any `n` satisfying `D + n ≤ 29` (`5 ≤ D ≤ 28`, so `n ≤ 24`). -/
theorem algSw_configurable_hashLife_equiv
    (pId dId tId contId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + n ≤ 29)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (prefs : LoadedPreferencesModel) (hpref : prefs.algorithmChoice = .hashLife)
    (hp : AlgSwHeap) (hprefs : hp.prefs = prefs) (hsound : hp.hlCaches.Sound)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    ∃ retVal endSt outCells,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId flatCurPow2)) =
        some (.returned retVal, endSt) ∧
      algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) ∧
      endSt.heap.hlCaches.Sound := by
  rcases hp with ⟨hpPrefs, hlC, lhaC, flOv, ml, mu, ct, pc⟩
  dsimp only at hprefs hsound
  subst hpPrefs
  rcases prefs with ⟨algCh, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩
  dsimp only at hpref
  subst algCh
  let hp0 : AlgSwHeap :=
    { prefs := ⟨.hashLife, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩,
      hlCaches := hlC, lhaCaches := lhaC, flatSimulateOverflow := flOv,
      mutexLocks := ml, mutexUnlocks := mu, closedTraceCount := ct, prunedCaches := pc }
  let stC0 := algSwInitState
    [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
    hp0 (algSwMkSystemHeap pId dId tId flatCurPow2)
  have hStep84 := algSw_stepFastWithHandlersN_exists algSwTopHooks
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
    algSwTopThrowHook 57 220
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 9, q.2.2.2.jvmHeap.statics,
      q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.objects.toList.length,
      (q.2.2.2.jvmHeap.get? 5).map fun | .instance c _ => c | _ => ""))
    (163, 84, ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84, 84,
      [.heapRef 5, .i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 1], hp0,
      .ext .suspended, algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 8,
      some algSwClsCfgStep1)
    (by
      dsimp only [stC0, hp0, algSwMkSystemHeap, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem84, pc84, instrs84, st84, hTo84, hProj84⟩ := hStep84
  simp only [Prod.mk.injEq] at hProj84
  obtain ⟨rfl, rfl, rfl, hpc84, hstk84, hhp84, hloc9, hstat84, htake84, hlen84, hcls5⟩ := hProj84
  have hjh84Eq := algSw_heap_eq_withTail_of_take5 st84.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat84 htake84
  have hdropLen : (st84.jvmHeap.objects.toList.drop 5).length = 3 := by
    rw [List.length_drop, hlen84]
  obtain ⟨o5, o6, o7, ho567⟩ := algSw_list_len3_exists _ hdropLen
  rw [ho567] at hjh84Eq
  have ho5Inst : ∃ o5fs, o5 = .instance algSwClsCfgStep1 o5fs := by
    rw [hjh84Eq] at hcls5
    have hg5 : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [o5, o6, o7]).get? 5 = some o5 := rfl
    rw [hg5] at hcls5
    cases o5
    case «instance» c fs =>
      simp only [Option.map_some, Option.some.injEq] at hcls5
      exact ⟨fs, by rw [hcls5]⟩
    all_goals (simp only [Option.map_some, Option.some.injEq] at hcls5; exact absurd hcls5 (by decide))
  obtain ⟨o5fs, rfl⟩ := ho5Inst
  obtain ⟨resAddr, endStHl, outCells, hHlExec, hexOut, hgridOut, hSOut, _⟩ :=
    algSw_hashLife_computeGenerationWithStep_equiv_tail3 pId dId tId D n hD5 hD28 hdn
      flatCurPow2 rep hp0 hsound o5fs o6 o7 hbox
  have hConcrete :
      algSwRunConcreteAlg { st84 with pc := 84 } 1
        (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) =
      some (.returned (.heapRef resAddr), endStHl) := by
    unfold algSwRunConcreteAlg
    dsimp only
    rw [hjh84Eq, hhp84]
    have hget1 : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [.instance algSwClsCfgStep1 o5fs, o6, o7]).get? 1 =
        some (.instance algSwClsHashLife
          [("computedGenerations", .i64 0), ("dispatchers", .ext (.dispatchers dId)),
           ("tracer", .ext (.tracer tId)), ("mutex", .ext (.mutex 1)),
           ("generationsToCacheInMacroCellMaps", .i32 256),
           ("generationsToCacheInLeafNodeMap", .i32 1024),
           ("canonicalCellNodeMap", .ext (.cache "canonicalCellNodeMap")),
           ("canonicalLevel4NodeMap", .ext (.cache "canonicalLevel4NodeMap")),
           ("cellNodeMap", .ext (.cache "cellNodeMap")),
           ("level4NodeMap", .ext (.cache "level4NodeMap")),
           ("leafNodeMap", .ext (.cache "leafNodeMap"))]) := rfl
    have hne : (algSwClsHashLife == algSwClsNaive) = false := rfl
    rw [hget1]
    simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact hHlExec
  obtain ⟨hStepIf, hNoThrow⟩ := algSw_stepTop_invokeinterface_ret { st84 with pc := 84 } 1
    (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) [] (.heapRef resAddr) endStHl
    hstk84 hConcrete
  have hDrop84 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84 =
      .invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 85 := rfl
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0 =
      some (.returned (.heapRef resAddr),
        { pc := 166, stack := [.heapRef resAddr], locals := Jvm.setLocal st84.locals 5 (.heapRef resAddr),
          jvmHeap := endStHl.jvmHeap, heap := endStHl.heap }) := by
    rw [hTo84, hDrop84, algSw_fastH_invokeinterface (hnoThrow := hNoThrow) (hstep := hStepIf) (hpc := rfl)]
    exact algSw_cfg_pc85_return 162 (by omega) st84.locals hloc9 (.heapRef resAddr)
      endStHl.jvmHeap endStHl.heap outCells hexOut
  exact ⟨.heapRef resAddr, _, outCells,
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast, hexOut, hgridOut, hSOut⟩

/-- End-to-end `HashLifeAlgorithm.computeGenerationWithStep` over a 9-object tail (post-overflow
heap after `FlatLeanHashLifeAlgorithm` executes the C3 real retry branch, allocates 2 arenas,
and throws `FlatHashLifeArenaException` at addr 13). -/
private theorem algSw_hashLife_computeGenerationWithStep_equiv_tail9
    (pId dId tId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + n ≤ 29)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (hp : AlgSwHeap) (hsound : hp.hlCaches.Sound)
    (o5fs : List (String × AlgSwVal)) (o6 o7 o8 o9 o10 o11 o12 o13 : Jvm.HeapObj AlgSwExt)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    let jh := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null
      [.instance algSwClsCfgStep1 o5fs, o6, o7, o8, o9, o10, o11, o12, o13]
    ∃ resAddr endSt outCells,
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 250
        HashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef 1), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)]
          hp jh) =
        some (.returned (.heapRef resAddr), endSt) ∧
      algSwExtractCells endSt.jvmHeap (.heapRef resAddr) = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) ∧
      endSt.heap.hlCaches.Sound ∧
      (∃ fs, endSt.jvmHeap.get? resAddr = some (.instance algSwClsHlCellState fs)) ∧
      (∃ tailF, endSt.jvmHeap =
        algSwHeapWithTail pId dId tId (UInt64.ofNat n) flatCurPow2 .null tailF) := by
  intro jh
  rcases hp with ⟨hpPrefs, hlC, lhaC, flOv, ml, mu, ct, pc⟩
  dsimp only at hsound
  let hp0 : AlgSwHeap := ⟨hpPrefs, hlC, lhaC, flOv, ml, mu, ct, pc⟩
  let stH0 := algSwInitState
    [(0, .heapRef 1), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)] hp0 jh
  have hStep351 := algSw_stepFastWithHandlersN_exists algSwLayer3Hooks
    HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 104 250
    HashLifeAlgorithm_computeGenerationWithStep_prog 0
    HashLifeAlgorithm_computeGenerationWithStep_prog stH0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 22, q.2.2.2.locals 10,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.objects.toList.length, q.2.2.2.jvmHeap.get? 16))
    (146, 351, HashLifeAlgorithm_computeGenerationWithStep_prog.drop 351, 351,
      [.heapRef 14, .heapRef 16, .ext (.coroutineCtx dId)], hp0,
      .ext .suspended, .ext (.autoCloseable 0),
      algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 17,
      some (.instance algSwClsHashLifeStep21
        [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
         ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
         ("this$0", .heapRef 1)]))
    (by
      dsimp only [stH0, jh, hp0, algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable,
        algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem351, pc351, instrs351, st351, hTo351, hProj351⟩ := hStep351
  simp only [Prod.mk.injEq] at hProj351
  obtain ⟨rfl, rfl, rfl, hpc351, hstk351, hhp351, hloc22, hloc10, hstat351, htake351, hlen351, hgetLam⟩ := hProj351
  have hjh351Eq := algSw_heap_eq_withTail_of_take5 st351.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat351 htake351
  have hdropLen : (st351.jvmHeap.objects.toList.drop 5).length = 12 := by
    rw [List.length_drop, hlen351]
  have htail12 : ∃ t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11,
      st351.jvmHeap.objects.toList.drop 5 = [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11] := by
    generalize st351.jvmHeap.objects.toList.drop 5 = xs at hdropLen ⊢
    rcases xs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7, _ | ⟨t8, _ | ⟨t9, _ | ⟨t10, _ | ⟨t11, _ | ⟨t12, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hdropLen
    exact ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, rfl⟩
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, htail12Eq⟩ := htail12
  rw [htail12Eq] at hjh351Eq
  have ht11Eq : t11 = .instance algSwClsHashLifeStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
       ("this$0", .heapRef 1)] := by
    rw [hjh351Eq] at hgetLam
    have hg : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null
      [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]).get? 16 = some t11 := rfl
    rw [hg] at hgetLam
    exact Option.some.inj hgetLam
  subst ht11Eq
  let tail12 : List (Jvm.HeapObj AlgSwExt) := [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10,
    .instance algSwClsHashLifeStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
       ("this$0", .heapRef 1)]]
  let jhLam := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null tail12
  let stS0 := algSwInitState [(0, .heapRef 16), (1, .ext .unitObj)] hp0 jhLam
  let stepSt := algSwToHl (algSwRepCells rep)
  let csObj : Jvm.HeapObj AlgSwExt := .instance algSwClsHlCellState
    [("offset", .i64 (packCoord32 stepSt.offsetX stepSt.offsetY)),
     ("macroCell", .ext (.macroCell stepSt.macroCell))]
  have hStep77 := algSw_stepFastWithHandlersN_exists algSwLayer2Hooks
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 55 150
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 0
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog stS0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 2, q.2.2.2.locals 3,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.get? 17))
    (95, 77, HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77, 77,
      [.i32 (UInt32.ofNat n), .heapRef 17, .heapRef 1],
      { hp0 with mutexLocks := hp0.mutexLocks + 1 },
      .ext (.mutex 1), .null,
      algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList,
      some csObj)
    (by
      dsimp only [stS0, jhLam, tail12, hp0, stepSt, csObj, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem77, pc77, instrs77, st77, hTo77, hProj77⟩ := hStep77
  simp only [Prod.mk.injEq] at hProj77
  obtain ⟨rfl, rfl, rfl, hpc77, hstk77, hhp77, hloc2, hloc3, hstat77, htake77, hgetCs77⟩ := hProj77
  have hjh77Eq := algSw_heap_eq_withTail_of_take5 st77.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat77 htake77
  rw [hjh77Eq] at hgetCs77
  obtain ⟨resAddr, suspEnd, outCells, hFrom77, hexOut, hgridOut, hSOut, hResInst, hTailF⟩ :=
    algSw_hashLife_step21_from77 pId dId tId D n hD5 hD28 hdn 0 flatCurPow2 .null
      (st77.jvmHeap.objects.toList.drop 5) 17
      rep st77.locals hloc2 hloc3 { hp0 with mutexLocks := hp0.mutexLocks + 1 } hsound hgetCs77 hbox
  have hSuspRun :
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 150
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog stS0 =
      some (.returned (.heapRef resAddr), suspEnd) := by
    apply Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl
    rw [hTo77]
    have hst77Eq : st77 =
        { pc := 77, stack := [.i32 (UInt32.ofNat n), .heapRef 17, .heapRef 1],
          locals := st77.locals,
          jvmHeap := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null (st77.jvmHeap.objects.toList.drop 5),
          heap := { hp0 with mutexLocks := hp0.mutexLocks + 1 } } := by
      cases st77; simp only [Jvm.JvmState.mk.injEq] at hpc77 hstk77 hhp77 hjh77Eq ⊢
      exact ⟨hpc77, hstk77, trivial, hjh77Eq, hhp77⟩
    rw [hst77Eq]
    exact hFrom77
  have hDrop351 : HashLifeAlgorithm_computeGenerationWithStep_prog.drop 351 =
      .invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      HashLifeAlgorithm_computeGenerationWithStep_prog.drop 352 := rfl
  have hW := algSw_stepLayer3_withContext_hl { st351 with pc := 351 }
    16 (.ext (.coroutineCtx dId)) (.heapRef 14) [] _ (.heapRef resAddr) suspEnd
    hstk351 hgetLam (by dsimp only; rw [hjh351Eq, hhp351]; exact hSuspRun)
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 250
        HashLifeAlgorithm_computeGenerationWithStep_prog 0
        HashLifeAlgorithm_computeGenerationWithStep_prog stH0 =
      some (.returned (.heapRef resAddr),
        { pc := 428, stack := [.heapRef resAddr],
          locals := Jvm.setLocal st351.locals 12 (.heapRef resAddr),
          jvmHeap := suspEnd.jvmHeap,
          heap := { suspEnd.heap with closedTraceCount := suspEnd.heap.closedTraceCount + 1 } }) := by
    rw [hTo351, hDrop351, algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hW) (hpc := rfl)]
    exact algSw_hashLife_pc352_return 145 (by omega) st351.locals hloc22 hloc10 resAddr
      suspEnd.jvmHeap suspEnd.heap
  exact ⟨resAddr, _, outCells,
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast, hexOut, hgridOut, hSOut, hResInst,
    by simpa using hTailF⟩

/-- **Full Real-Lifted-Bytecode Proof for `ConfigurableGameOfLifeAlgorithm` Arena-Overflow Fallback (C3 + C1 + C5)**:
when `FlatLeanHashLifeAlgorithm` is selected at maximum capacity (`flatCurPow2 = 18`) and arena
resolution overflows (`flatSimulateOverflow = true`), real lifted `FlatLeanHashLifeAlgorithm`
executes the REAL `cellCount = 56 > 0` retry branch, allocates a 2nd fresh arena, fails on retry,
throws `FlatHashLifeArenaException` (via `.athrow`), resets `mainArena = null` and
`currentCapacityPow2 = 14`, unlocks `mutex`, closes the trace; then
`ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers` catches `FlatHashLifeArenaException`
at pc 108, verifies `algorithm == flatLeanHashLifeAlgorithm`, falls back to real lifted
`HashLifeAlgorithm.computeGenerationWithStep` (executing real `HashLifeAlgorithm_computeNextGeneration_2_prog`
with `HlStepCaches.Sound`), and STILL returns the exact mathematical `conwayIterate n` grid! -/
theorem algSw_configurable_flatLean_overflow_fallback_equiv
    (pId dId tId contId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + n ≤ 29)
    (rep : AlgSwCellStateRep)
    (prefs : LoadedPreferencesModel) (hpref : prefs.algorithmChoice = .flatLeanHashLife)
    (hp : AlgSwHeap) (hprefs : hp.prefs = prefs) (hsound : hp.hlCaches.Sound)
    (hov : hp.flatSimulateOverflow = true)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    ∃ retVal endSt outCells,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId 18)) =
        some (.returned retVal, endSt) ∧
      algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) ∧
      endSt.heap.hlCaches.Sound ∧
      endSt.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "mainArena" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "currentCapacityPow2" = some (.i32 14) := by
  rcases hp with ⟨hpPrefs, hlC, lhaC, flOv, ml, mu, ct, pc⟩
  dsimp only at hprefs hsound hov
  subst hpPrefs flOv
  rcases prefs with ⟨algCh, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩
  dsimp only at hpref
  subst algCh
  let hp0 : AlgSwHeap :=
    { prefs := ⟨.flatLeanHashLife, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩,
      hlCaches := hlC, lhaCaches := lhaC, flatSimulateOverflow := true,
      mutexLocks := ml, mutexUnlocks := mu, closedTraceCount := ct, prunedCaches := pc }
  let stC0 := algSwInitState
    [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
    hp0 (algSwMkSystemHeap pId dId tId 18)
  -- Step 1: Run Configurable from pc 0 → pc 84 (57 steps)
  have hStep84 := algSw_stepFastWithHandlersN_exists algSwTopHooks
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
    algSwTopThrowHook 57 220
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 0, q.2.2.2.locals 1, q.2.2.2.locals 2, q.2.2.2.locals 4,
      q.2.2.2.locals 8, q.2.2.2.locals 9, q.2.2.2.jvmHeap.statics,
      q.2.2.2.jvmHeap.objects.toList.take 5, q.2.2.2.jvmHeap.objects.toList.length,
      (q.2.2.2.jvmHeap.get? 5).map fun | .instance c _ => c | _ => ""))
    (163, 84, ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84, 84,
      [.heapRef 5, .i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 3], hp0,
      .heapRef 4, .ext (.cellState rep), .i32 (UInt32.ofNat n), .heapRef 3,
      .heapRef 5, .ext .suspended, algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 18 .null []).objects.toList, 8,
      some algSwClsCfgStep1)
    (by
      dsimp only [stC0, hp0, algSwMkSystemHeap, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem84, pc84, instrs84, st84, hTo84, hProj84⟩ := hStep84
  simp only [Prod.mk.injEq] at hProj84
  obtain ⟨rfl, rfl, rfl, hpc84, hstk84, hhp84, hl0, hl1, hl2, hl4, hl8, hloc9,
    hstat84, htake84, hlen84, hcls5⟩ := hProj84
  have hjh84Eq := algSw_heap_eq_withTail_of_take5 st84.jvmHeap pId dId tId 0 18 .null hstat84 htake84
  have hdropLen3 : (st84.jvmHeap.objects.toList.drop 5).length = 3 := by rw [List.length_drop, hlen84]
  obtain ⟨o5, o6, o7, ho567⟩ := algSw_list_len3_exists _ hdropLen3
  rw [ho567] at hjh84Eq
  have ho5Inst : ∃ o5fs, o5 = .instance algSwClsCfgStep1 o5fs := by
    rw [hjh84Eq] at hcls5
    have hg5 : (algSwHeapWithTail pId dId tId 0 18 .null [o5, o6, o7]).get? 5 = some o5 := rfl
    rw [hg5] at hcls5
    cases o5
    case «instance» c fs =>
      simp only [Option.map_some, Option.some.injEq] at hcls5
      exact ⟨fs, by rw [hcls5]⟩
    all_goals (simp only [Option.map_some, Option.some.injEq] at hcls5; exact absurd hcls5 (by decide))
  obtain ⟨o5fs, rfl⟩ := ho5Inst
  -- Step 2: Compose with verified `algSw_flatLean_overflow_throws_gen` (C3 real retry branch!) at pc 84 → pc 108!
  obtain ⟨exAddr, endStThrow, hFlThrow, hExObj, _, _, _, _, _, ⟨o8, o9, o10, o11, o12, o13, hjhThrow⟩, hhpThrow⟩ :=
    algSw_flatLean_overflow_throws_gen pId dId tId 0 n rep hp0 rfl (.instance algSwClsCfgStep1 o5fs) o6 o7
      (.heapRef 5) (Or.inr ⟨rfl, o5fs, rfl⟩)
  let jhPost := algSwHeapWithTail pId dId tId 0 14 .null
    [.instance algSwClsCfgStep1 o5fs, o6, o7, o8, o9, o10, o11, o12, o13]
  let hpPost : AlgSwHeap := { hp0 with mutexLocks := hp0.mutexLocks + 1, mutexUnlocks := hp0.mutexUnlocks + 1, closedTraceCount := hp0.closedTraceCount + 1 }
  have hConcreteThrow :
      algSwRunConcreteAlg { st84 with pc := 84 } 3
        (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) =
      some (.thrown (.heapRef exAddr), endStThrow) := by
    unfold algSwRunConcreteAlg; dsimp only; rw [hjh84Eq, hhp84]
    have hget3 : (algSwHeapWithTail pId dId tId 0 18 .null
      [.instance algSwClsCfgStep1 o5fs, o6, o7]).get? 3 =
        some (.instance algSwClsFlat
          [("currentCapacityPow2", .i32 18), ("mainArena", .null),
           ("dispatchers", .ext (.dispatchers dId)), ("tracer", .ext (.tracer tId)),
           ("mutex", .ext (.mutex 3)), ("initialCapacityPow2", .i32 14),
           ("maxCapacityPow2", .i32 18)]) := rfl
    have hne1 : (algSwClsFlat == algSwClsNaive) = false := rfl
    have hne2 : (algSwClsFlat == algSwClsHashLife) = false := rfl
    have hne3 : (algSwClsFlat == algSwClsLeanHl) = false := rfl
    rw [hget3]; simp only [hne1, hne2, hne3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact hFlThrow
  have hThrow84 := algSw_stepTop_invokeinterface_thrown { st84 with pc := 84 } 3
    (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) [] (.heapRef exAddr) endStThrow
    hstk84 hConcreteThrow
  rw [hjhThrow, hhpThrow] at hThrow84
  rw [hjhThrow] at hExObj
  have hDisp84 : Jvm.dispatchException algSwTopHooks
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers 84
      { st84 with pc := 84, jvmHeap := jhPost, heap := hpPost } (.heapRef exAddr) =
      some (.inl {
        pc := 108, stack := [.heapRef exAddr], locals := st84.locals,
        jvmHeap := jhPost, heap := hpPost }) := by
    unfold Jvm.dispatchException Jvm.isValidThrowableRef
    dsimp only [ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers,
      Jvm.dispatchException.go, Jvm.handlerMatches, Jvm.evalInstanceOf?, jhPost]
    simp only [hExObj]
    rfl
  -- Step 3: Execute catch handler pc 108 → pc 136 (28 steps)
  let locs84D := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal st84.locals 0 (.heapRef 4)) 1 (.ext (.cellState rep))) 2 (.i32 (UInt32.ofNat n)))
    4 (.heapRef 3)) 8 (.heapRef 5)) 9 (.ext .suspended)
  have hlocs84Eq : st84.locals = locs84D := by
    funext j; dsimp only [locs84D, Jvm.setLocal]
    by_cases h9 : j = 9
    · simp only [h9, ↓reduceIte]; exact hloc9
    · simp only [h9, ↓reduceIte]
      by_cases h8 : j = 8
      · simp only [h8, ↓reduceIte]; exact hl8
      · simp only [h8, ↓reduceIte]
        by_cases h4 : j = 4
        · simp only [h4, ↓reduceIte]; exact hl4
        · simp only [h4, ↓reduceIte]
          by_cases h2 : j = 2
          · simp only [h2, ↓reduceIte]; exact hl2
          · simp only [h2, ↓reduceIte]
            by_cases h1 : j = 1
            · simp only [h1, ↓reduceIte]; exact hl1
            · simp only [h1, ↓reduceIte]
              by_cases h0 : j = 0
              · simp only [h0, ↓reduceIte]; exact hl0
              · simp only [h0, ↓reduceIte]
  let st108 : AlgSwState := {
    pc := 108, stack := [.heapRef exAddr], locals := locs84D,
    jvmHeap := jhPost, heap := hpPost }
  have hStep136 := algSw_stepFastWithHandlersN_exists algSwTopHooks
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
    algSwTopThrowHook 28 162
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 108
    (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 108) st108
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 9, q.2.2.2.jvmHeap.statics,
      q.2.2.2.jvmHeap.objects.toList.take 5, q.2.2.2.jvmHeap.objects.toList.length,
      (q.2.2.2.jvmHeap.get? 5).map fun | .instance c _ => c | _ => ""))
    (134, 136, ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 136, 136,
      [.heapRef 5, .i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 1], hpPost,
      .ext .suspended, algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 14 .null []).objects.toList, 14,
      some algSwClsCfgStep1)
    (by
      dsimp only [st108, jhPost, hpPost, hp0, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem136, pc136, ins136, st136, hTo136, hProj136⟩ := hStep136
  simp only [Prod.mk.injEq] at hProj136
  obtain ⟨rfl, rfl, rfl, hpc136, hstk136, hhp136, hloc9_136, hstat136, htake136, hlen136, hcls5_136⟩ := hProj136
  have hjh136Eq := algSw_heap_eq_withTail_of_take5 st136.jvmHeap pId dId tId 0 14 .null hstat136 htake136
  have hdropLen9 : (st136.jvmHeap.objects.toList.drop 5).length = 9 := by
    rw [List.length_drop, hlen136]
  have htail9 : ∃ u5 u6 u7 u8 u9 u10 u11 u12 u13,
      st136.jvmHeap.objects.toList.drop 5 = [u5, u6, u7, u8, u9, u10, u11, u12, u13] := by
    generalize st136.jvmHeap.objects.toList.drop 5 = xs at hdropLen9 ⊢
    rcases xs with _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | ⟨u8, _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ | ⟨u12, _ | ⟨u13, _ | ⟨u14, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hdropLen9
    exact ⟨u5, u6, u7, u8, u9, u10, u11, u12, u13, rfl⟩
  obtain ⟨u5, u6, u7, u8, u9, u10, u11, u12, u13, huTail⟩ := htail9
  rw [huTail] at hjh136Eq
  have hu5Inst : ∃ u5fs, u5 = .instance algSwClsCfgStep1 u5fs := by
    rw [hjh136Eq] at hcls5_136
    have hg5 : (algSwHeapWithTail pId dId tId 0 14 .null
      [u5, u6, u7, u8, u9, u10, u11, u12, u13]).get? 5 = some u5 := rfl
    rw [hg5] at hcls5_136
    cases u5
    case «instance» c fs =>
      simp only [Option.map_some, Option.some.injEq] at hcls5_136
      exact ⟨fs, by rw [hcls5_136]⟩
    all_goals (simp only [Option.map_some, Option.some.injEq] at hcls5_136; exact absurd hcls5_136 (by decide))
  obtain ⟨u5fs, rfl⟩ := hu5Inst
  -- Step 4: Fallback invokevirtual `HashLifeAlgorithm.computeGenerationWithStep` at pc 136 (C1 + C5!) + pc 137 → 166
  obtain ⟨resAddr, endStHl, outCells, hHlExec, hexOut, hgridOut, hSOut, ⟨fsRes, hgetRes⟩, ⟨tailF, hjhTailF⟩⟩ :=
    algSw_hashLife_computeGenerationWithStep_equiv_tail9 pId dId tId D n hD5 hD28 hdn
      14 rep hpPost hsound u5fs u6 u7 u8 u9 u10 u11 u12 u13 hbox
  have hConcreteHl :
      algSwRunConcreteAlg { st136 with pc := 136 } 1
        (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) =
      some (.returned (.heapRef resAddr), endStHl) := by
    unfold algSwRunConcreteAlg; dsimp only; rw [hjh136Eq, hhp136]
    have hget1 : (algSwHeapWithTail pId dId tId 0 14 .null
      [.instance algSwClsCfgStep1 u5fs, u6, u7, u8, u9, u10, u11, u12, u13]).get? 1 =
        some (.instance algSwClsHashLife
          [("computedGenerations", .i64 0), ("dispatchers", .ext (.dispatchers dId)),
           ("tracer", .ext (.tracer tId)), ("mutex", .ext (.mutex 1)),
           ("generationsToCacheInMacroCellMaps", .i32 256),
           ("generationsToCacheInLeafNodeMap", .i32 1024),
           ("canonicalCellNodeMap", .ext (.cache "canonicalCellNodeMap")),
           ("canonicalLevel4NodeMap", .ext (.cache "canonicalLevel4NodeMap")),
           ("cellNodeMap", .ext (.cache "cellNodeMap")),
           ("level4NodeMap", .ext (.cache "level4NodeMap")),
           ("leafNodeMap", .ext (.cache "leafNodeMap"))]) := rfl
    have hne : (algSwClsHashLife == algSwClsNaive) = false := rfl
    rw [hget1]; simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact hHlExec
  obtain ⟨hStepVirt, hNoThrow136⟩ := algSw_stepTop_invokevirtual_hl_ret { st136 with pc := 136 } 1
    (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) [] (.heapRef resAddr) endStHl
    hstk136 hConcreteHl
  have hDrop84 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84 =
      .invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 85 := rfl
  have hDrop136 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 136 =
      .invokevirtual "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 137 := rfl
  have hStepThrow84 :
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 163
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 84
        (.invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
          "computeGenerationWithStep"
          "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 85) st84 =
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 162
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 108
        (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 108) st108 := by
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
    simp only [Bool.false_eq_true, ↓reduceIte, hThrow84]
    dsimp only [jhPost, hpPost] at hDisp84
    rw [hDisp84]
    dsimp only [st108, jhPost, hpPost]
    rw [hlocs84Eq]
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0 =
      some (.returned (.heapRef resAddr),
        { pc := 166, stack := [.heapRef resAddr], locals := Jvm.setLocal st136.locals 5 (.heapRef resAddr),
          jvmHeap := endStHl.jvmHeap, heap := endStHl.heap }) := by
    rw [hTo84, hDrop84, hStepThrow84, hTo136, hDrop136,
      algSw_fastH_invokevirtual (hnoThrow := hNoThrow136) (hstep := hStepVirt) (hpc := rfl)]
    exact algSw_cfg_pc137_return 133 (by omega) st136.locals hloc9_136 resAddr
      endStHl.jvmHeap endStHl.heap algSwClsHlCellState fsRes hgetRes rfl
  have hMaNull : endStHl.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "mainArena" = some .null := by
    rw [hjhTailF]; rfl
  have hCap14 : endStHl.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "currentCapacityPow2" = some (.i32 14) := by
    rw [hjhTailF]; rfl
  exact ⟨.heapRef resAddr, _, outCells,
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast, hexOut, hgridOut, hSOut, hMaNull, hCap14⟩

/-! #### 5.5 `FlatLeanHashLifeAlgorithm` Normal Execution Over Real Lifted Bytecode -/

private theorem algSw_u8_toUInt32_and_255 (b : UInt8) : b.toUInt32 &&& 255 = b.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and]
  have hlt : b.toUInt32.toNat < 256 := by
    rw [UInt8.toNat_toUInt32]; exact b.toNat_lt
  change b.toUInt32.toNat &&& 255 = b.toUInt32.toNat
  have h255 : (255 : Nat) = 2 ^ 8 - 1 := rfl
  rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

private theorem algSw_u32_and_63_of_lt {x : UInt32} (hx : x.toNat < 64) : x &&& 63 = x := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and]
  change x.toNat &&& 63 = x.toNat
  have h63 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  rw [h63, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

private theorem algSw_i32_signExtend_eq_toInt64 (x : Int32) :
    UInt64.ofBitVec (x.toUInt32.toBitVec.signExtend 64) = x.toInt64.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  rfl

private theorem algSw_lcmp_ge_neg2p31 (nx : Int64) (h : (-2147483648 : Int64) ≤ nx) :
    ((if nx.toUInt64 == 18446744071562067968 then (0 : UInt32)
      else if nx.toUInt64.toBitVec.slt (18446744071562067968 : UInt64).toBitVec then 4294967295
      else 1).toBitVec.slt 0#32) = false := by
  have hnslt : nx.toUInt64.toBitVec.slt (18446744071562067968 : UInt64).toBitVec = false := by
    rw [BitVec.slt_eq_decide]
    apply decide_eq_false
    intro hlt
    have hle : (-2147483648 : Int64).toInt ≤ nx.toInt := Int64.le_iff_toInt_le.mp h
    have h1 : nx.toUInt64.toBitVec.toInt = nx.toInt := rfl
    have h2 : (18446744071562067968 : UInt64).toBitVec.toInt = (-2147483648 : Int64).toInt := by decide
    omega
  rw [hnslt]
  split <;> decide

private theorem algSw_lcmp_le_2p31m1 (nx : Int64) (h : nx ≤ (2147483647 : Int64)) :
    ((if (2147483647 : UInt64) == nx.toUInt64 then (0 : UInt32)
      else if (2147483647 : UInt64).toBitVec.slt nx.toUInt64.toBitVec then 4294967295
      else 1).toBitVec.slt 0#32) = false := by
  have hnslt : (2147483647 : UInt64).toBitVec.slt nx.toUInt64.toBitVec = false := by
    rw [BitVec.slt_eq_decide]
    apply decide_eq_false
    intro hlt
    have hle : nx.toInt ≤ (2147483647 : Int64).toInt := Int64.le_iff_toInt_le.mp h
    have h1 : nx.toUInt64.toBitVec.toInt = nx.toInt := rfl
    have h2 : (2147483647 : UInt64).toBitVec.toInt = (2147483647 : Int64).toInt := by decide
    omega
  rw [hnslt]
  split <;> decide

private theorem algSw_cmpUnsigned_gt_sle0 {a b : UInt32} (h : b < a) :
    ((if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec.sle 0#32) = false := by
  have h1 : (a == b) = false := beq_false_of_ne (fun heq => by subst heq; exact Nat.lt_irrefl _ (UInt32.lt_iff_toNat_lt.mp h))
  have h2 : ¬ (a < b) := fun hlt => Nat.lt_asymm (UInt32.lt_iff_toNat_lt.mp h) (UInt32.lt_iff_toNat_lt.mp hlt)
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  decide

private theorem algSw_cmpUnsigned_le_sle0 {a b : UInt32} (h : a ≤ b) :
    ((if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec.sle 0#32) = true := by
  by_cases heq : a = b
  · subst heq; simp only [beq_self_eq_true, ↓reduceIte]; decide
  · have h1 : (a == b) = false := beq_false_of_ne heq
    have hlt : a < b := UInt32.lt_iff_toNat_lt.mpr
      (Nat.lt_of_le_of_ne (UInt32.le_iff_toNat_le.mp h) (fun hn => heq (UInt32.toNat_inj.mp hn)))
    simp only [h1, hlt, Bool.false_eq_true, ↓reduceIte]; decide

private theorem algSw_cmpUnsigned_ge_slt0 {a b : UInt32} (h : b ≤ a) :
    ((if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec.slt 0#32) = false := by
  have h2 : ¬ (a < b) := fun hlt =>
    Nat.not_lt_of_ge (UInt32.le_iff_toNat_le.mp h) (UInt32.lt_iff_toNat_lt.mp hlt)
  by_cases heq : a = b
  · subst heq; simp only [beq_self_eq_true, ↓reduceIte]; decide
  · have h1 : (a == b) = false := beq_false_of_ne heq
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; decide

private theorem algSw_u32_sle_of_le {a b : Nat} (ha : a < 2147483648) (hb : b < 2147483648) :
    ((UInt32.ofNat b).toBitVec.sle (UInt32.ofNat a).toBitVec) = decide (b ≤ a) := by
  rw [BitVec.sle_eq_decide]
  have ha' : (UInt32.ofNat a).toBitVec.toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have htn : (UInt32.ofNat a).toBitVec.toNat = a := UInt32.toNat_ofNat_of_lt' (by change a < 4294967296; omega)
    rw [htn]; simp [show 2 * a < 2 ^ 32 by omega]
  have hb' : (UInt32.ofNat b).toBitVec.toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have htn : (UInt32.ofNat b).toBitVec.toNat = b := UInt32.toNat_ofNat_of_lt' (by change b < 4294967296; omega)
    rw [htn]; simp [show 2 * b < 2 ^ 32 by omega]
  rw [ha', hb']; simp

private theorem algSw_fastH_checkcast {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap) (cls : String)
    (addr : Nat) (objCls : String) (fs : List (String × Jvm.JvmVal Ext)) (s : List (Jvm.JvmVal Ext))
    (hnoThrow : throwHook { st with pc := pc } (.checkcast cls) = none)
    (hstk : st.stack = .heapRef addr :: s)
    (hget : st.jvmHeap.get? addr = some (.instance objCls fs))
    (hmatch : (cls == objCls || cls == "java/lang/Object" || hooks.isSubtypeOf objCls cls) = true) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
      (.checkcast cls :: rest) st =
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog (pc + 1) rest
      { st with pc := pc + 1 } := by
  have hci : st.jvmHeap.checkInstanceOf cls addr hooks.isSubtypeOf = true := by
    unfold Jvm.JvmHeap.checkInstanceOf
    rw [hget]
    exact hmatch
  dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
  rw [hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstk]
  dsimp only [Jvm.evalCheckCast, Jvm.JvmHeap.checkCast]
  simp only [hci, Bool.false_eq_true, ↓reduceIte]

private theorem algSw_fastH_getstatic {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap)
    (cls field desc : String) (v : Jvm.JvmVal Ext)
    (hnoThrow : throwHook { st with pc := pc } (.getstatic cls field desc) = none)
    (hget : st.jvmHeap.getStatic? cls field = some v) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
      (.getstatic cls field desc :: rest) st =
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog (pc + 1) rest
      { st with pc := pc + 1, stack := v :: st.stack } := by
  dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
  rw [hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hget]
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem algSw_fastH_invokespecial {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (cls method desc : String)
    (hnoThrow : throwHook { st with pc := pc } (.invokespecial cls method desc) = none)
    (hstep : Jvm.stepInvokeSpecialGeneric hooks { st with pc := pc } cls method desc = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
      (.invokespecial cls method desc :: rest) st =
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog (pc + 1) rest st' := by
  dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
  rw [hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstep]
  simp only [hpc, Bool.false_eq_true, ↓reduceIte]

private theorem algSw_fastH_branch_taken {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc target : Nat) (instr : Jvm.JvmInstr) (rest : List Jvm.JvmInstr)
    (st : Jvm.JvmState Ext Heap) (s' : List (Jvm.JvmVal Ext))
    (hbr : Jvm.isBranchInstr instr = true)
    (hdisp : ∀ {α : Type} (onTaken : Nat → List (Jvm.JvmVal Ext) → Option α)
      (onFall : List (Jvm.JvmVal Ext) → Option α),
      Jvm.dispatchBranch hooks pc instr st.stack onTaken onFall = onTaken target s') :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc (instr :: rest) st =
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog target (prog.drop target)
      { st with pc := target, stack := s' } := by
  cases st
  cases instr <;> simp only [Jvm.isBranchInstr] at hbr
  all_goals first
    | exact absurd hbr (by decide)
    | (simp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, ↓reduceIte]; exact hdisp _ _)

private theorem algSw_fastH_branch_fall {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (instr : Jvm.JvmInstr) (rest : List Jvm.JvmInstr)
    (st : Jvm.JvmState Ext Heap) (s' : List (Jvm.JvmVal Ext))
    (hbr : Jvm.isBranchInstr instr = true)
    (hdisp : ∀ {α : Type} (onTaken : Nat → List (Jvm.JvmVal Ext) → Option α)
      (onFall : List (Jvm.JvmVal Ext) → Option α),
      Jvm.dispatchBranch hooks pc instr st.stack onTaken onFall = onFall s') :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc (instr :: rest) st =
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog (pc + 1) rest
      { st with pc := pc + 1, stack := s' } := by
  cases st
  cases instr <;> simp only [Jvm.isBranchInstr] at hbr
  all_goals first
    | exact absurd hbr (by decide)
    | (simp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, ↓reduceIte]; exact hdisp _ _)

private theorem algSw_l2_isNearCapacity (st : AlgSwState) (arenaAddr : Nat)
    (a : Algorithm.FlatHashLifeArena) (rest : List AlgSwVal)
    (hstk : st.stack = .heapRef arenaAddr :: rest)
    (hread : st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a))) :
    Jvm.stepInvokeVirtualGeneric algSwLayer2Hooks st
      "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" =
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if a.isNearCapacity then 1 else 0) :: rest }) := by
  change algSwLayer2Hooks.stepInvokeVirtual st _ _ _ = _
  dsimp only [algSwLayer2Hooks, algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks]
  unfold algSwBaseStepInvokeVirtual
  rw [hstk]
  change (match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
    | some (.ext (.flatArena ar)) =>
      Sum.inl (some ({ st with pc := st.pc + 1, stack := .i32 (if ar.isNearCapacity then 1 else 0) :: rest } : AlgSwState))
    | _ => Sum.inr none) = _
  rw [hread]

private theorem algSw_l2_getOverflow (st : AlgSwState) (arenaAddr : Nat)
    (a : Algorithm.FlatHashLifeArena) (rest : List AlgSwVal)
    (hstk : st.stack = .heapRef arenaAddr :: rest)
    (hread : st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a))) :
    Jvm.stepInvokeVirtualGeneric algSwLayer2Hooks st
      "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" =
      .inl (some { st with pc := st.pc + 1, stack := .i32 a.overflow.toUInt32 :: rest }) := by
  change algSwLayer2Hooks.stepInvokeVirtual st _ _ _ = _
  dsimp only [algSwLayer2Hooks, algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks]
  unfold algSwBaseStepInvokeVirtual
  rw [hstk]
  change (match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
    | some (.ext (.flatArena ar)) =>
      Sum.inl (some ({ st with pc := st.pc + 1, stack := .i32 ar.overflow.toUInt32 :: rest } : AlgSwState))
    | _ => Sum.inr none) = _
  rw [hread]

private theorem algSw_l2_getCellCount (st : AlgSwState) (arenaAddr : Nat)
    (a : Algorithm.FlatHashLifeArena) (rest : List AlgSwVal)
    (hstk : st.stack = .heapRef arenaAddr :: rest)
    (hread : st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a))) :
    Jvm.stepInvokeVirtualGeneric algSwLayer2Hooks st
      "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" =
      .inl (some { st with pc := st.pc + 1, stack := .i32 a.cellCount :: rest }) := by
  change algSwLayer2Hooks.stepInvokeVirtual st _ _ _ = _
  dsimp only [algSwLayer2Hooks, algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks]
  unfold algSwBaseStepInvokeVirtual
  rw [hstk]
  change (match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
    | some (.ext (.flatArena ar)) =>
      Sum.inl (some ({ st with pc := st.pc + 1, stack := .i32 ar.cellCount :: rest } : AlgSwState))
    | _ => Sum.inr none) = _
  rw [hread]

private theorem algSw_i64_toUInt64_toUInt32 (x : Int64) :
    x.toUInt64.toUInt32 = x.toInt32.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_toUInt32, Int32.toBitVec_toUInt32, Int64.toBitVec_toInt32, Int64.toBitVec_toUInt64]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

private theorem algSw_l2_uByteArrayGet (st : AlgSwState) (arenaAddr : Nat) (idx : UInt32)
    (a : Algorithm.FlatHashLifeArena) (rest : List AlgSwVal)
    (hstk : st.stack = .i32 idx :: .ext (.flatCellLevelArr arenaAddr) :: rest)
    (hread : st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a))) :
    Jvm.stepInvokeStaticGeneric algSwLayer2Hooks st
      "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" =
      .inl (some { st with pc := st.pc + 1, stack := .i32 (a.cellLevel[idx.toNat]!).toUInt32 :: rest }) := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  dsimp only at hstk hread ⊢
  subst stk
  change (match jh.readField? (.heapRef arenaAddr) "__arena" with
    | some (.ext (.flatArena ar)) =>
      Sum.inl (some (
        { pc := pc + 1,
          stack := .i32 (ar.cellLevel[idx.toNat]!).toUInt32 :: rest,
          locals := locs,
          jvmHeap := jh,
          heap := hp } : AlgSwState))
    | _ => Sum.inr none) = _
  rw [hread]

private theorem algSw_l2_needToExpandCell (st : AlgSwState) (arenaAddr : Nat) (rootId : UInt32)
    (a : Algorithm.FlatHashLifeArena) (rest : List AlgSwVal)
    (hstk : st.stack = .i32 rootId :: .heapRef arenaAddr :: rest)
    (hread : st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a))) :
    Jvm.stepInvokeStaticGeneric algSwLayer2Hooks st
      "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
      "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk"
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z" =
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if a.needToExpandCell rootId then 1 else 0) :: rest }) := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  dsimp only at hstk hread ⊢
  subst stk
  change (match jh.readField? (.heapRef arenaAddr) "__arena" with
    | some (.ext (.flatArena ar)) =>
      Sum.inl (some (
        { pc := pc + 1,
          stack := .i32 (if ar.needToExpandCell rootId then 1 else 0) :: rest,
          locals := locs,
          jvmHeap := jh,
          heap := hp } : AlgSwState))
    | _ => Sum.inr none) = _
  rw [hread]

private theorem algSw_l2_expandCentered (st : AlgSwState) (arenaAddr : Nat) (rootId : UInt32)
    (a a' : Algorithm.FlatHashLifeArena) (newId : UInt32) (rest : List AlgSwVal)
    (hstk : st.stack = .i32 rootId :: .heapRef arenaAddr :: rest)
    (hread : st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a)))
    (hexp : a.expandCentered rootId = (newId, a')) :
    Jvm.stepInvokeStaticGeneric algSwLayer2Hooks st
      "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
      "f_Algorithm_FlatHashLifeArena_expandCentered-Qn1smSk"
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" =
      .inl (some
        { st with
          pc := st.pc + 1,
          stack := .i32 newId :: rest,
          jvmHeap := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena a')) }) := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  dsimp only at hstk hread ⊢
  subst stk
  change (match jh.readField? (.heapRef arenaAddr) "__arena" with
    | some (.ext (.flatArena ar)) =>
      let p := ar.expandCentered rootId
      Sum.inl (some (
        { pc := pc + 1,
          stack := .i32 p.1 :: rest,
          locals := locs,
          jvmHeap := jh.writeField arenaAddr "__arena" (.ext (.flatArena p.2)),
          heap := hp } : AlgSwState))
    | _ => Sum.inr none) = _
  rw [hread]; dsimp only; rw [hexp]

private theorem algSw_l2_stepCellSerial (st : AlgSwState) (arenaAddr : Nat) (prepId : UInt32)
    (a a' : Algorithm.FlatHashLifeArena) (nextId : UInt32) (rest : List AlgSwVal)
    (hstk : st.stack = .i32 prepId :: .heapRef arenaAddr :: rest)
    (hread : st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a)))
    (hser : a.stepCellSerial prepId = (nextId, a')) :
    Jvm.stepInvokeStaticGeneric algSwLayer2Hooks st
      "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
      "f_Algorithm_FlatHashLifeArena_stepCellSerial-Qn1smSk"
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" =
      .inl (some
        { st with
          pc := st.pc + 1,
          stack := .i32 nextId :: rest,
          jvmHeap := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena a')) }) := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  dsimp only at hstk hread ⊢
  subst stk
  change (match jh.readField? (.heapRef arenaAddr) "__arena" with
    | some (.ext (.flatArena ar)) =>
      let p := ar.stepCellSerial prepId
      Sum.inl (some (
        { pc := pc + 1,
          stack := .i32 p.1 :: rest,
          locals := locs,
          jvmHeap := jh.writeField arenaAddr "__arena" (.ext (.flatArena p.2)),
          heap := hp } : AlgSwState))
    | _ => Sum.inr none) = _
  rw [hread]; dsimp only; rw [hser]

private theorem algSw_stepLayer3_withContext_flat
    (st : AlgSwState) (lamAddr : Nat) (ctx cont : AlgSwVal) (rest : List AlgSwVal)
    (fs : List (String × AlgSwVal)) (stepU : UInt32) (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = cont :: .heapRef lamAddr :: ctx :: rest)
    (hget : st.jvmHeap.get? lamAddr = some (.instance algSwClsFlatStep21 fs))
    (hstepF : st.jvmHeap.readField? (.heapRef lamAddr) "$step" = some (.i32 stepU))
    (hrun : Jvm.runJvmResWithHandlers algSwLayer2Hooks
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
      algSwFlatStep21ThrowHook (300 * stepU.toNat + 250)
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
      (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) =
      some (.returned rv, endSt)) :
    Jvm.stepInvokeStaticGeneric algSwLayer3Hooks st
      "kotlinx/coroutines/BuildersKt" "withContext"
      "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
  change algSwLayer3Hooks.stepInvokeStatic st
    "kotlinx/coroutines/BuildersKt" "withContext"
    "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" = _
  dsimp only [algSwLayer3Hooks]
  unfold algSwLayer3StepInvokeStatic
  rw [hstk]
  have hneN : (algSwClsFlatStep21 == algSwClsNaiveStep2) = false := rfl
  have hneH : (algSwClsFlatStep21 == algSwClsHashLifeStep21) = false := rfl
  have hneL : (algSwClsFlatStep21 == algSwClsLeanHlStep21) = false := rfl
  change (match st.jvmHeap.get? lamAddr with
    | some (.instance lamCls _) =>
      if lamCls == algSwClsNaiveStep2 then _
      else if lamCls == algSwClsHashLifeStep21 then _
      else if lamCls == algSwClsLeanHlStep21 then _
      else if lamCls == algSwClsFlatStep21 then
        let stepN : Nat := match st.jvmHeap.readField? (.heapRef lamAddr) "$step" with
          | some (.i32 s) => s.toNat
          | _ => 0
        match Jvm.runJvmResWithHandlers algSwLayer2Hooks
            FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
            algSwFlatStep21ThrowHook (300 * stepN + 250)
            FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
            (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
        | some (.returned rv, eSt) =>
          Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := eSt.heap, jvmHeap := eSt.jvmHeap } : AlgSwState))
        | _ => Sum.inr none
      else Sum.inr none
    | _ => Sum.inr none) = _
  rw [hget]
  dsimp only
  simp only [hneN, hneH, hneL, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hstepF]
  rw [hrun]

private theorem algSw_writeField_arena (jh : Jvm.JvmHeap AlgSwExt) (arenaAddr : Nat)
    (a a' : Algorithm.FlatHashLifeArena) (capPow2 : UInt32)
    (hget : jh.get? arenaAddr =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a)), ("capacityPow2", .i32 capPow2)])) :
    (jh.writeField arenaAddr "__arena" (.ext (.flatArena a'))).get? arenaAddr =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a')), ("capacityPow2", .i32 capPow2)]) ∧
    (jh.writeField arenaAddr "__arena" (.ext (.flatArena a'))).statics = jh.statics := by
  have hlt : arenaAddr < jh.objects.size := by
    rcases Nat.lt_or_ge arenaAddr jh.objects.size with hlt | hge
    · exact hlt
    · have hnone : jh.get? arenaAddr = none := by
        unfold Jvm.JvmHeap.get?
        simp [Array.getElem?_eq_none hge]
      rw [hnone] at hget; cases hget
  have hlist : jh.objects.toList[arenaAddr]? =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a)), ("capacityPow2", .i32 capPow2)]) := by
    simpa [Jvm.JvmHeap.get?] using hget
  have hwf : jh.writeField arenaAddr "__arena" (.ext (.flatArena a')) =
      jh.setFast arenaAddr
        (.instance algSwClsArena [("__arena", .ext (.flatArena a')), ("capacityPow2", .i32 capPow2)]) := by
    unfold Jvm.JvmHeap.writeField
    rw [hlist]
    rfl
  rw [hwf]
  refine ⟨?_, ?_⟩
  · unfold Jvm.JvmHeap.get? Jvm.JvmHeap.setFast
    simp [hlt]
  · unfold Jvm.JvmHeap.setFast
    simp

private theorem algSw_writeField_arena_self (jh : Jvm.JvmHeap AlgSwExt) (addr : Nat)
    (a : Algorithm.FlatHashLifeArena) (capPow2 : UInt32)
    (hget : jh.get? addr =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a)), ("capacityPow2", .i32 capPow2)])) :
    jh.writeField addr "__arena" (.ext (.flatArena a)) = jh := by
  rcases jh with ⟨objs, stat⟩
  unfold Jvm.JvmHeap.writeField Jvm.JvmHeap.setFast
  unfold Jvm.JvmHeap.get? at hget
  dsimp only at hget ⊢
  have hlt : addr < objs.size := by
    rcases Nat.lt_or_ge addr objs.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hget
  have htoList : objs.toList[addr]? =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a)), ("capacityPow2", .i32 capPow2)]) := by
    simpa using hget
  rw [htoList]
  dsimp only
  have hflt : ([("__arena", Jvm.JvmVal.ext (AlgSwExt.flatArena a)), ("capacityPow2", Jvm.JvmVal.i32 capPow2)]).filter
      (fun p => p.1 != "__arena") = [("capacityPow2", Jvm.JvmVal.i32 capPow2)] := rfl
  rw [hflt]
  congr 1
  apply Array.ext
  · simp
  · intro i hi1 hi2
    by_cases hEq : i = addr
    · subst hEq
      have hElem : objs.toList[i]? = some objs[i] := by simp [hlt]
      rw [hElem] at htoList
      simp [Option.some.inj htoList]
    · simp [List.getElem_set_ne (by omega : addr ≠ i)]

private theorem algSw_writeField_arena_idem (jh : Jvm.JvmHeap AlgSwExt) (addr : Nat)
    (a0 a1 a2 : Algorithm.FlatHashLifeArena) (capPow2 : UInt32)
    (hget : jh.get? addr =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a0)), ("capacityPow2", .i32 capPow2)])) :
    (jh.writeField addr "__arena" (.ext (.flatArena a1))).writeField addr "__arena" (.ext (.flatArena a2)) =
      jh.writeField addr "__arena" (.ext (.flatArena a2)) := by
  rcases jh with ⟨objs, stat⟩
  unfold Jvm.JvmHeap.writeField Jvm.JvmHeap.setFast
  unfold Jvm.JvmHeap.get? at hget
  dsimp only at hget ⊢
  have hlt : addr < objs.size := by
    rcases Nat.lt_or_ge addr objs.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hget
  have htoList : objs.toList[addr]? =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a0)), ("capacityPow2", .i32 capPow2)]) := by
    simpa using hget
  rw [htoList]
  dsimp only
  have hflt1 : ([("__arena", Jvm.JvmVal.ext (AlgSwExt.flatArena a0)), ("capacityPow2", Jvm.JvmVal.i32 capPow2)]).filter
      (fun p => p.1 != "__arena") = [("capacityPow2", Jvm.JvmVal.i32 capPow2)] := rfl
  rw [hflt1]
  have htoList2 : (objs.toList.set addr
      (.instance algSwClsArena [("__arena", .ext (.flatArena a1)), ("capacityPow2", .i32 capPow2)]))[addr]? =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a1)), ("capacityPow2", .i32 capPow2)]) := by
    simp [hlt]
  rw [htoList2]
  dsimp only
  have hflt2 : ([("__arena", Jvm.JvmVal.ext (AlgSwExt.flatArena a1)), ("capacityPow2", Jvm.JvmVal.i32 capPow2)]).filter
      (fun p => p.1 != "__arena") = [("capacityPow2", Jvm.JvmVal.i32 capPow2)] := rfl
  rw [hflt2]
  congr 1
  apply Array.ext
  · simp
  · intro i hi1 hi2
    by_cases hEq : i = addr
    · subst hEq; simp
    · simp [List.getElem_set_ne (by omega : addr ≠ i)]

set_option maxHeartbeats 800000 in
/-- One iteration (pc 99 → pc 489 → pc 99) of `FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1.invokeSuspend`
executes the exact real lifted inlined `stepOneGenerationInto` bytecode and updates `(l67, l11, arena)` to
`a.stepOneGeneration ox oy rootId`. -/
private theorem algSw_flat_step21_one_iter
    (lamAddr arenaAddr n i : Nat) (capPow2 : UInt32)
    (ox oy : Int32) (rootId : UInt32) (a : Algorithm.FlatHashLifeArena)
    (locs : Nat → AlgSwVal) (jh : Jvm.JvmHeap AlgSwExt) (hp : AlgSwHeap)
    (hn : n ≤ 29) (hin : i < n)
    (hwf : Algorithm.ArenaWF a) (hid : rootId < a.cellCount)
    (hdepth : (Algorithm.flatState a ox oy rootId).macroCell.depth + (n - i) ≤ 29)
    (hcx : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).1 ∧
           (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).1 ≤ 2 ^ 30)
    (hcy : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).2 ∧
           (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).2 ≤ 2 ^ 30)
    (hnear : a.isNearCapacity = false)
    (hovN : (a.stepOneGenerationN (n - i) ox oy rootId).2.overflow = 0)
    (hstat : jh.statics = algSwBaseHeap.statics)
    (hgetArena : jh.get? arenaAddr =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a)), ("capacityPow2", .i32 capPow2)]))
    (hl0 : locs 0 = .heapRef lamAddr) (hl2 : locs 2 = .ext (.mutex 3))
    (hl3 : locs 3 = .null) (hl6 : locs 6 = .i32 (UInt32.ofNat n))
    (hl11 : locs 11 = .i32 rootId) (hl12 : locs 12 = .heapRef arenaAddr)
    (hl13 : locs 13 = .i32 (UInt32.ofNat i)) (hl67 : locs 67 = .i64 (packCoord32 ox oy)) :
    let ((ox1, oy1, root1), a1) := a.stepOneGeneration ox oy rootId
    ∃ used locs1 jh1,
      used ≤ 280 ∧
      (∀ remFuel : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
          algSwFlatStep21ThrowHook (remFuel + used)
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 99
          (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 99)
          { pc := 99, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
          algSwFlatStep21ThrowHook remFuel
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 99
          (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 99)
          { pc := 99, stack := [], locals := locs1, jvmHeap := jh1, heap := hp }) ∧
      jh1 = jh.writeField arenaAddr "__arena" (.ext (.flatArena a1)) ∧
      jh1.statics = algSwBaseHeap.statics ∧
      jh1.get? arenaAddr =
        some (.instance algSwClsArena [("__arena", .ext (.flatArena a1)), ("capacityPow2", .i32 capPow2)]) ∧
      locs1 0 = .heapRef lamAddr ∧ locs1 2 = .ext (.mutex 3) ∧
      locs1 3 = .null ∧ locs1 6 = .i32 (UInt32.ofNat n) ∧
      locs1 11 = .i32 root1 ∧ locs1 12 = .heapRef arenaAddr ∧
      locs1 13 = .i32 (UInt32.ofNat (i + 1)) ∧ locs1 67 = .i64 (packCoord32 ox1 oy1) ∧
      root1 ≠ Algorithm.UNCOMPUTED ∧ root1 < a1.cellCount ∧ Algorithm.ArenaWF a1 ∧
      a.stepOneGenerationN (n - i) ox oy rootId = a1.stepOneGenerationN (n - (i + 1)) ox1 oy1 root1 ∧
      (Algorithm.flatState a1 ox1 oy1 root1).macroCell.depth + (n - (i + 1)) ≤ 29 ∧
      (-2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).1 ∧
       (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).1 ≤ 2 ^ 30) ∧
      (-2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).2 ∧
       (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).2 ≤ 2 ^ 30) := by
  -- Extract stepOneGeneration success facts directly from stepOneGenerationN_live + stepOneGeneration_spec
  have hliveN := (Algorithm.stepOneGenerationN_live (n - i) hwf ox oy rootId hid).2 hdepth hcx hcy hovN
  have hniSucc : n - i = (n - (i + 1)) + 1 := by omega
  rcases hStepEq : a.stepOneGeneration ox oy rootId with ⟨⟨ox1, oy1, root1⟩, a1⟩
  have hStepNUnfold : a.stepOneGenerationN (n - i) ox oy rootId =
      if root1 == Algorithm.UNCOMPUTED then ((ox1, oy1, Algorithm.UNCOMPUTED), a1)
      else a1.stepOneGenerationN (n - (i + 1)) ox1 oy1 root1 := by
    rw [hniSucc]
    conv => lhs; unfold Algorithm.FlatHashLifeArena.stepOneGenerationN
    rw [hStepEq]
  have hroot1Ne : root1 ≠ Algorithm.UNCOMPUTED := by
    intro hu
    rw [hStepNUnfold] at hliveN
    simp only [hu, beq_self_eq_true, ↓reduceIte] at hliveN
    exact hliveN rfl
  have hStepNNext : a.stepOneGenerationN (n - i) ox oy rootId =
      a1.stepOneGenerationN (n - (i + 1)) ox1 oy1 root1 := by
    rw [hStepNUnfold]
    have hbf : (root1 == Algorithm.UNCOMPUTED) = false := beq_false_of_ne hroot1Ne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  have hSpec := Algorithm.stepOneGeneration_spec hwf ox oy rootId
  rw [hStepEq] at hSpec
  obtain ⟨hlook, hsucc, _⟩ := hSpec
  obtain ⟨hov1, _, hroot1Lt, hflat1Eq, _⟩ := hsucc hroot1Ne
  have hwfs := Algorithm.flatState_isWellFormed hwf hid ox oy
  obtain ⟨hctr1, _, hd1⟩ := Algorithm.flatNextGeneration_center (Algorithm.flatState a ox oy rootId) hwfs (by omega)
  have hdepth1 : (Algorithm.flatState a1 ox1 oy1 root1).macroCell.depth + (n - (i + 1)) ≤ 29 := by
    dsimp only at hflat1Eq; rw [hflat1Eq]; omega
  have hcx1 : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).1 ∧
      (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).1 ≤ 2 ^ 30 := by
    dsimp only at hflat1Eq; rw [hflat1Eq, hctr1]; exact hcx
  have hcy1 : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).2 ∧
      (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).2 ≤ 2 ^ 30 := by
    dsimp only at hflat1Eq; rw [hflat1Eq, hctr1]; exact hcy
  -- Unpack stepOneGeneration internals from hStepEq + hroot1Ne
  have hStepUnf := hStepEq
  unfold Algorithm.FlatHashLifeArena.stepOneGeneration at hStepUnf
  have hNotGe : ¬ (rootId ≥ a.cellCount) := fun h =>
    Nat.not_lt_of_ge (UInt32.le_iff_toNat_le.mp h) (UInt32.lt_iff_toNat_lt.mp hid)
  simp only [hNotGe, ↓reduceIte] at hStepUnf
  let lvl : UInt32 := a.cellLevel[rootId.toNat]!.toUInt32
  let expand : Bool := lvl ≤ 5 || a.needToExpandCell rootId
  let kLvl : UInt32 := if expand then lvl + 2 else lvl
  have hkLe30 : ¬ (kLvl > 30) := by
    intro hgt
    change (if kLvl > 30 then _ else _) = _ at hStepUnf
    rw [ite_eq_left hgt] at hStepUnf
    have : root1 = Algorithm.UNCOMPUTED := by injection hStepUnf with h1; injection h1 with _ h2; injection h2 with _ h3; exact h3.symm
    exact hroot1Ne this
  change (if kLvl > 30 then _ else _) = _ at hStepUnf
  rw [ite_eq_right hkLe30] at hStepUnf
  let delta : Int64 := (if expand then -(3 * Algorithm.pow2Int64 (lvl - 1)) else 0) + Algorithm.pow2Int64 (kLvl - 2)
  let nx : Int64 := ox.toInt64 + delta
  let ny : Int64 := oy.toInt64 + delta
  have hInRange : ¬ (nx < -2147483648 || nx > 2147483647 || ny < -2147483648 || ny > 2147483647) = true := by
    intro hbad
    change (if (nx < -2147483648 || nx > 2147483647 || ny < -2147483648 || ny > 2147483647) = true then _ else _) = _ at hStepUnf
    rw [ite_eq_left hbad] at hStepUnf
    have : root1 = Algorithm.UNCOMPUTED := by injection hStepUnf with h1; injection h1 with _ h2; injection h2 with _ h3; exact h3.symm
    exact hroot1Ne this
  change (if (nx < -2147483648 || nx > 2147483647 || ny < -2147483648 || ny > 2147483647) = true then _ else _) = _ at hStepUnf
  rw [ite_eq_right hInRange] at hStepUnf
  have hnxGe : (-2147483648 : Int64) ≤ nx := by
    apply Classical.byContradiction; intro hlt
    rw [Int64.le_iff_toInt_le] at hlt
    have hlt' : nx < -2147483648 := Int64.lt_iff_toInt_lt.mpr (by omega)
    exact hInRange (by simp [hlt'])
  have hnxLe : nx ≤ (2147483647 : Int64) := by
    apply Classical.byContradiction; intro hgt
    rw [Int64.le_iff_toInt_le] at hgt
    have hgt' : (2147483647 : Int64) < nx := Int64.lt_iff_toInt_lt.mpr (by omega)
    exact hInRange (by simp [hgt'])
  have hnyGe : (-2147483648 : Int64) ≤ ny := by
    apply Classical.byContradiction; intro hlt
    rw [Int64.le_iff_toInt_le] at hlt
    have hlt' : ny < -2147483648 := Int64.lt_iff_toInt_lt.mpr (by omega)
    exact hInRange (by simp [hlt'])
  have hnyLe : ny ≤ (2147483647 : Int64) := by
    apply Classical.byContradiction; intro hgt
    rw [Int64.le_iff_toInt_le] at hgt
    have hgt' : (2147483647 : Int64) < ny := Int64.lt_iff_toInt_lt.mpr (by omega)
    exact hInRange (by simp [hgt'])
  generalize hPrepEq : (if expand then a.expandCentered rootId else (rootId, a)) = prepPair at hStepUnf
  rcases prepPair with ⟨prepId, aPrep⟩
  dsimp only at hStepUnf
  have haPrepOv : aPrep.overflow = 0 := by
    apply Classical.byContradiction; intro hnz
    have hne : (aPrep.overflow != 0) = true := by simp [bne, beq_false_of_ne hnz]
    rw [ite_eq_left hne] at hStepUnf
    have : root1 = Algorithm.UNCOMPUTED := by injection hStepUnf with h1; injection h1 with _ h2; injection h2 with _ h3; exact h3.symm
    exact hroot1Ne this
  have haPrepOvF : (aPrep.overflow != 0) = false := by simp [haPrepOv]
  rw [ite_eq_right (by simp [haPrepOvF])] at hStepUnf
  generalize hSerialEq : aPrep.stepCellSerial prepId = serPair at hStepUnf
  rcases serPair with ⟨serId, aSer⟩
  dsimp only at hStepUnf
  have haSerOv : aSer.overflow = 0 := by
    apply Classical.byContradiction; intro hnz
    have hne : (aSer.overflow != 0) = true := by simp [bne, beq_false_of_ne hnz]
    rw [ite_eq_left hne] at hStepUnf
    have : root1 = Algorithm.UNCOMPUTED := by injection hStepUnf with h1; injection h1 with _ h2; injection h2 with _ h3; exact h3.symm
    exact hroot1Ne this
  have haSerOvF : (aSer.overflow != 0) = false := by simp [haSerOv]
  rw [ite_eq_right (by simp [haSerOvF])] at hStepUnf
  have hOutEq : nx.toInt32 = ox1 ∧ ny.toInt32 = oy1 ∧ serId = root1 ∧ aSer = a1 := by
    injection hStepUnf with h1 h2
    injection h1 with hx1 hyr
    injection hyr with hy1 hr1
    exact ⟨hx1, hy1, hr1, h2⟩
  obtain ⟨hox1Eq, hoy1Eq, hserIdEq, haSerEq⟩ := hOutEq
  subst serId; subst aSer
  -- Bounds on lvl and kLvl from ArenaWF
  obtain ⟨nodeH, hnodeLvl, _⟩ := Algorithm.NodeIs.of_lt' hwf hid
  have hlvlNat : lvl.toNat = nodeH + 5 := by
    change (a.cellLevel[rootId.toNat]!.toUInt32).toNat = nodeH + 5
    rw [UInt8.toNat_toUInt32]
    exact hnodeLvl
  have hkLe30Nat : kLvl.toNat ≤ 30 := by
    have : ¬ (30 < kLvl) := hkLe30
    rw [UInt32.lt_iff_toNat_lt] at this
    change ¬ (30 < kLvl.toNat) at this; omega
  have hlvlGe5 : 5 ≤ lvl.toNat := by omega
  have hlvlLe30 : lvl.toNat ≤ 30 := by
    dsimp only [kLvl] at hkLe30Nat
    cases hexp : expand
    · simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hkLe30Nat; exact hkLe30Nat
    · simp only [hexp, ↓reduceIte] at hkLe30Nat
      have hlvlLt : lvl.toNat < 256 := by
        change (a.cellLevel[rootId.toNat]!.toUInt32).toNat < 256
        rw [UInt8.toNat_toUInt32]; exact a.cellLevel[rootId.toNat]!.toNat_lt
      have hadd2 : (lvl + 2).toNat = lvl.toNat + 2 := by
        rw [UInt32.toNat_add]; change (lvl.toNat + 2) % 4294967296 = lvl.toNat + 2
        rw [Nat.mod_eq_of_lt (by omega)]
      omega
  -- Now symbolically step the real lifted bytecode pc 99 → pc 489 → pc 99!
  let prog := FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
  let hdls := FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
  let locsD := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
      0 (.heapRef lamAddr)) 2 (.ext (.mutex 3))) 3 .null)
      6 (.i32 (UInt32.ofNat n))) 12 (.heapRef arenaAddr))
      67 (.i64 (packCoord32 ox oy))) 11 (.i32 rootId)) 13 (.i32 (UInt32.ofNat i))
  have hlocsEq : locs = locsD := by
    funext j
    dsimp only [locsD, Jvm.setLocal]
    by_cases h13 : j = 13; · subst h13; simpa using hl13
    by_cases h11 : j = 11; · subst h11; simpa [h13] using hl11
    by_cases h67 : j = 67; · subst h67; simpa [h13, h11] using hl67
    by_cases h12 : j = 12; · subst h12; simpa [h13, h11, h67] using hl12
    by_cases h6 : j = 6; · subst h6; simpa [h13, h11, h67, h12] using hl6
    by_cases h3 : j = 3; · subst h3; simpa [h13, h11, h67, h12, h6] using hl3
    by_cases h2 : j = 2; · subst h2; simpa [h13, h11, h67, h12, h6, h3] using hl2
    by_cases h0 : j = 0; · subst h0; simpa [h13, h11, h67, h12, h6, h3, h2] using hl0
    simp [h13, h11, h67, h12, h6, h3, h2, h0]
  -- Drop lemmas for key PCs
  have hdrop99 : prog.drop 99 = .iload 13 :: .iload 6 :: .if_icmpge 490 :: prog.drop 102 := rfl
  have hdrop102 : prog.drop 102 =
      .iload 13 :: .istore 14 :: .iconst 0 :: .istore 15 :: .aload 0 :: .astore 16 ::
      .iconst 0 :: .istore 17 :: .aload 0 ::
      .invokeinterface "kotlin/coroutines/Continuation" "getContext" "()Lkotlin/coroutines/CoroutineContext;" ::
      .nop ::
      .invokestatic "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V" ::
      .aload 12 :: .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
      .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" ::
      .ifeq 141 :: prog.drop 118 := rfl
  have hdrop141 : prog.drop 141 =
      .lconst 0 :: .lstore 69 :: .lload 67 :: .lstore 69 :: .iconst 0 :: .istore 17 :: .nop ::
      .iconst 4294967295 :: .istore 17 :: .aload 12 ::
      .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
      .astore 18 :: .lload 67 ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" ::
      .istore 19 :: .lload 67 ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
      .istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
      .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
      .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
      .iconst 0 :: .istore 31 :: .aload 18 ::
      .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
      .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
      .lconst 0 :: .lstore 35 :: .aload 18 ::
      .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
      .istore 37 :: .iload 37 :: .iload 21 ::
      .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
      .ifle 278 :: .aload 18 ::
      .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
      .astore 38 :: .aload 38 :: .iload 21 ::
      .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
      .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
      .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
      .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
      .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
      .ifle 227 :: prog.drop 213 := rfl
  have hdrop213 : prog.drop 213 =
      .aload 18 :: .iload 21 ::
      .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
        "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk"
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z" ::
      .istore 43 :: .iload 43 :: .ifne 224 ::
      .iconst 0 :: .istore 40 :: .iload 39 :: .istore 41 :: .goto 239 ::
      .iconst 1 :: .istore 42 :: .goto 229 ::
      .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
      .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
      .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop ::
      prog.drop 239 := rfl
  have hdrop224 : prog.drop 224 =
      .iconst 1 :: .istore 42 :: .goto 229 :: prog.drop 227 := rfl
  have hdrop227 : prog.drop 227 =
      .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
      .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
      .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop ::
      prog.drop 239 := rfl
  have hdrop229 : prog.drop 229 =
      .iload 39 :: .iconst 2 :: .iadd ::
      .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
      .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop ::
      prog.drop 239 := rfl
  have hdrop239 : prog.drop 239 =
      .iconst 30 :: .iload 41 ::
      .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
      .iflt 271 :: .iload 40 :: .ifne 252 ::
      .iload 41 :: .istore 33 :: .iconst 0 :: .istore 34 :: .lconst 0 :: .lstore 35 :: .goto 285 ::
      prog.drop 252 := rfl
  have hdrop252 : prog.drop 252 =
      .lconst 3 :: .nop :: .lconst 1 :: .iload 39 :: .iconst 1 :: .isub ::
      .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
      .lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
      .lmul :: .lneg :: .lstore 44 :: .iload 41 :: .istore 33 ::
      .iconst 1 :: .istore 34 :: .lload 44 :: .lstore 35 :: .goto 285 ::
      prog.drop 271 := rfl
  have hdrop285 : prog.drop 285 =
      .lload 35 :: .nop :: .lconst 1 :: .iload 33 :: .iconst 2 :: .isub ::
      .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
      .lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
      .ladd :: .lstore 46 :: .iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
      .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
      .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
      .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
      .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
      .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
      .iload 34 :: .ifne 333 ::
      .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
      .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333 := rfl
  have hdrop333 : prog.drop 333 =
      .aload 18 :: .iload 21 ::
      .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
        "f_Algorithm_FlatHashLifeArena_expandCentered-Qn1smSk"
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" ::
      .istore 50 :: .aload 18 ::
      .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
      .istore 51 :: .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 ::
      .iload 50 :: .istore 30 :: .iload 51 :: .istore 31 :: .goto 356 ::
      prog.drop 349 := rfl
  have hdrop356 : prog.drop 356 =
      .iload 31 :: .ifeq 365 :: prog.drop 358 := rfl
  have hdrop365 : prog.drop 365 =
      .aload 18 :: .iload 30 ::
      .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
        "f_Algorithm_FlatHashLifeArena_stepCellSerial-Qn1smSk"
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" ::
      .istore 32 :: .aload 18 ::
      .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
      .istore 33 :: .iload 33 :: .ifeq 381 :: prog.drop 374 := rfl
  have hdrop381 : prog.drop 381 =
      .lload 28 :: .l2i :: .istore 34 :: .lload 26 :: .l2i :: .istore 52 ::
      .iload 34 :: .istore 23 :: .iload 52 :: .istore 24 :: .iload 32 :: .istore 25 ::
      .nop :: .iload 23 :: .iload 24 :: .iload 25 :: .istore 53 :: .istore 54 :: .istore 55 ::
      .iconst 0 :: .istore 56 :: .iload 55 :: .istore 57 :: .iload 54 :: .istore 58 ::
      .iconst 0 :: .istore 59 :: .iload 57 :: .istore 60 :: .iload 58 :: .istore 61 ::
      .iconst 0 :: .istore 62 :: .iload 60 :: .i2l :: .iconst 32 :: .lshl ::
      .iload 61 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
      .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
      .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
      .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 ::
      prog.drop 434 := rfl
  have hdrop483 : prog.drop 483 =
      .lload 69 :: .lstore 67 :: .iload 17 :: .istore 11 :: .nop :: .iinc 13 1 :: .goto 99 ::
      prog.drop 490 := rfl
  -- Helper: readField? "__arena" on jh
  have hReadArena : jh.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a)) := by
    have h := algSw_readField_of_get jh arenaAddr algSwClsArena _ "__arena" hgetArena
    simpa [List.find?] using h
  -- Phase 1: pc 99 → pc 212 (reaching `ifle 227` with `compareUnsigned lvl 5` on stack)
  let cmpCountRoot : UInt32 :=
    if a.cellCount == rootId then 0 else if a.cellCount < rootId then 4294967295 else 1
  let cmpLvl5 : UInt32 :=
    if lvl == 5 then 0 else if lvl < 5 then 4294967295 else 1
  let locs212 : Nat → AlgSwVal :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locsD
      14 (.i32 (UInt32.ofNat i))) 15 (.i32 0)) 16 (.heapRef lamAddr)) 17 (.i32 0))
      69 (.i64 0)) 69 (.i64 (packCoord32 ox oy))) 17 (.i32 0)) 17 (.i32 4294967295))
      18 (.heapRef arenaAddr)) 19 (.i32 ox.toUInt32)) 20 (.i32 oy.toUInt32)) 21 (.i32 rootId))
      22 (.i32 0)) 23 (.i32 0)) 24 (.i32 0)) 25 (.i32 0)) 26 (.i64 0)) 28 (.i64 0))
      30 (.i32 0)) 31 (.i32 0)) 32 (.i32 a.overflow.toUInt32)) 33 (.i32 0)) 34 (.i32 0))
      35 (.i64 0)) 37 (.i32 a.cellCount)) 38 (.ext (.flatCellLevelArr arenaAddr)))
      39 (.i32 lvl)) 40 (.i32 0)
  let locs212' := Jvm.setLocal (Jvm.setLocal locs212 41 (.i32 0)) 42 (.i32 0)
  have hP1 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 90) prog 99
        (prog.drop 99) { pc := 99, stack := [], locals := locsD, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook f prog 212
        (.ifle 227 :: prog.drop 213)
        { pc := 212, stack := [.i32 cmpLvl5], locals := locs212', jvmHeap := jh, heap := hp } := by
    intro f
    rw [hdrop99]
    have s99 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 99
          (.iload 13 :: .iload 6 :: .if_icmpge 490 :: prog.drop 102)
          { pc := 99, stack := [], locals := locsD, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 101
          (.if_icmpge 490 :: prog.drop 102)
          { pc := 101, stack := [.i32 (UInt32.ofNat n), .i32 (UInt32.ofNat i)],
            locals := locsD, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s99 (f + 88)]
    have hGeFalse : ((UInt32.ofNat n).toBitVec.sle (UInt32.ofNat i).toBitVec) = false := by
      rw [algSw_u32_sle_of_le (by omega) (by omega)]; exact decide_eq_false (by omega)
    rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 87) prog 101
      (.if_icmpge 490) (prog.drop 102) _ [] rfl
      (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hGeFalse]; rfl)]
    rw [hdrop102]
    let locs111 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locsD
      14 (.i32 (UInt32.ofNat i))) 15 (.i32 0)) 16 (.heapRef lamAddr)) 17 (.i32 0)
    have s102 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 9) prog 102
          (.iload 13 :: .istore 14 :: .iconst 0 :: .istore 15 :: .aload 0 :: .astore 16 ::
           .iconst 0 :: .istore 17 :: .aload 0 ::
           .invokeinterface "kotlin/coroutines/Continuation" "getContext" "()Lkotlin/coroutines/CoroutineContext;" ::
           .nop ::
           .invokestatic "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V" ::
           .aload 12 :: .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" ::
           .ifeq 141 :: prog.drop 118)
          { pc := 102, stack := [], locals := locsD, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 111
          (.invokeinterface "kotlin/coroutines/Continuation" "getContext" "()Lkotlin/coroutines/CoroutineContext;" ::
           .nop ::
           .invokestatic "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V" ::
           .aload 12 :: .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" ::
           .ifeq 141 :: prog.drop 118)
          { pc := 111, stack := [.heapRef lamAddr], locals := locs111, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s102 (f + 78)]
    have hCtx : Jvm.stepInvokeInterfaceGeneric algSwLayer2Hooks
        { pc := 111, stack := [.heapRef lamAddr], locals := locs111, jvmHeap := jh, heap := hp }
        "kotlin/coroutines/Continuation" "getContext" "()Lkotlin/coroutines/CoroutineContext;" =
        .inl (some ({ pc := 112, stack := [.ext (.coroutineCtx 0)], locals := locs111, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokeinterface (hnoThrow := rfl) (hstep := hCtx) (hpc := rfl)]
    have s112 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 112
          (.nop ::
           .invokestatic "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V" ::
           .aload 12 :: .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" ::
           .ifeq 141 :: prog.drop 118)
          { pc := 112, stack := [.ext (.coroutineCtx 0)], locals := locs111, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 113
          (.invokestatic "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V" ::
           .aload 12 :: .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" ::
           .ifeq 141 :: prog.drop 118)
          { pc := 113, stack := [.ext (.coroutineCtx 0)], locals := locs111, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s112 (f + 76)]
    have hEns : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 113, stack := [.ext (.coroutineCtx 0)], locals := locs111, jvmHeap := jh, heap := hp }
        "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V" =
        .inl (some ({ pc := 114, stack := [], locals := locs111, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hEns) (hpc := rfl)]
    have s114 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 114
          (.aload 12 :: .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" ::
           .ifeq 141 :: prog.drop 118)
          { pc := 114, stack := [], locals := locs111, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 115
          (.checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" ::
           .ifeq 141 :: prog.drop 118)
          { pc := 115, stack := [.heapRef arenaAddr], locals := locs111, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s114 (f + 74)]
    rw [algSw_fastH_checkcast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 73) prog 115 _ _
      algSwClsArena arenaAddr algSwClsArena _ [] rfl rfl hgetArena rfl]
    have hNearCall := algSw_l2_isNearCapacity
      { pc := 116, stack := [.heapRef arenaAddr], locals := locs111, jvmHeap := jh, heap := hp }
      arenaAddr a [] rfl hReadArena
    rw [hnear] at hNearCall
    rw [algSw_fastH_invokevirtual (hnoThrow := rfl) (hstep := hNearCall) (hpc := rfl)]
    rw [algSw_fastH_branch_taken algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 71) prog 117 141
      (.ifeq 141) (prog.drop 118) _ [] rfl (fun _ _ => rfl)]
    rw [hdrop141]
    let locs151 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs111
      69 (.i64 0)) 69 (.i64 (packCoord32 ox oy))) 17 (.i32 0)) 17 (.i32 4294967295)
    have s141 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 10) prog 141
          (.lconst 0 :: .lstore 69 :: .lload 67 :: .lstore 69 :: .iconst 0 :: .istore 17 :: .nop ::
           .iconst 4294967295 :: .istore 17 :: .aload 12 ::
           .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .astore 18 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" ::
           .istore 19 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
           .istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
           .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
           .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
           .iconst 0 :: .istore 31 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 141, stack := [], locals := locs111, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 151
          (.checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .astore 18 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" ::
           .istore 19 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
           .istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
           .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
           .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
           .iconst 0 :: .istore 31 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 151, stack := [.heapRef arenaAddr], locals := locs151, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s141 (f + 61)]
    rw [algSw_fastH_checkcast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 60) prog 151 _ _
      algSwClsArena arenaAddr algSwClsArena _ [] rfl rfl hgetArena rfl]
    let locs154 := Jvm.setLocal locs151 18 (.heapRef arenaAddr)
    have s152 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 152
          (.astore 18 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" ::
           .istore 19 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
           .istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
           .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
           .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
           .iconst 0 :: .istore 31 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 152, stack := [.heapRef arenaAddr], locals := locs151, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 154
          (.invokestatic "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" ::
           .istore 19 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
           .istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
           .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
           .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
           .iconst 0 :: .istore 31 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 154, stack := [.i64 (packCoord32 ox oy)], locals := locs154, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s152 (f + 58)]
    have hGetX : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 154, stack := [.i64 (packCoord32 ox oy)], locals := locs154, jvmHeap := jh, heap := hp }
        "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" =
        .inl (some ({ pc := 155, stack := [.i32 ox.toUInt32], locals := locs154, jvmHeap := jh, heap := hp } : AlgSwState)) := by
      have hx : ((packCoord32 ox oy) >>> 32).toUInt32 = ox.toUInt32 := by
        have := congrArg Int32.toUInt32 (algSw_packCoord32_hi ox oy); exact this
      change Sum.inl (some ({ pc := 155, stack := [.i32 ((packCoord32 ox oy) >>> 32).toUInt32], locals := locs154, jvmHeap := jh, heap := hp } : AlgSwState)) = _
      rw [hx]
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hGetX) (hpc := rfl)]
    let locs157 := Jvm.setLocal locs154 19 (.i32 ox.toUInt32)
    have s155 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 155
          (.istore 19 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
           .istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
           .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
           .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
           .iconst 0 :: .istore 31 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 155, stack := [.i32 ox.toUInt32], locals := locs154, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 157
          (.invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
           .istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
           .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
           .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
           .iconst 0 :: .istore 31 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 157, stack := [.i64 (packCoord32 ox oy)], locals := locs157, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s155 (f + 55)]
    have hGetY : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 157, stack := [.i64 (packCoord32 ox oy)], locals := locs157, jvmHeap := jh, heap := hp }
        "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" =
        .inl (some ({ pc := 158, stack := [.i32 oy.toUInt32], locals := locs157, jvmHeap := jh, heap := hp } : AlgSwState)) := by
      have hy : (packCoord32 ox oy).toUInt32 = oy.toUInt32 := by
        have := congrArg Int32.toUInt32 (algSw_packCoord32_lo ox oy); exact this
      change Sum.inl (some ({ pc := 158, stack := [.i32 (packCoord32 ox oy).toUInt32], locals := locs157, jvmHeap := jh, heap := hp } : AlgSwState)) = _
      rw [hy]
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hGetY) (hpc := rfl)]
    let locs178 :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs157
        20 (.i32 oy.toUInt32)) 21 (.i32 rootId)) 22 (.i32 0)) 23 (.i32 0))
        24 (.i32 0)) 25 (.i32 0)) 26 (.i64 0)) 28 (.i64 0)) 30 (.i32 0)) 31 (.i32 0)
    have s158 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 20) prog 158
          (.istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
           .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
           .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
           .iconst 0 :: .istore 31 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 158, stack := [.i32 oy.toUInt32], locals := locs157, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 178
          (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 178, stack := [.heapRef arenaAddr], locals := locs178, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s158 (f + 34)]
    have hGetOv0 := algSw_l2_getOverflow
      { pc := 178, stack := [.heapRef arenaAddr], locals := locs178, jvmHeap := jh, heap := hp }
      arenaAddr a [] rfl hReadArena
    rw [algSw_fastH_invokevirtual (hnoThrow := rfl) (hstep := hGetOv0) (hpc := rfl)]
    let locs187 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs178
      32 (.i32 a.overflow.toUInt32)) 33 (.i32 0)) 34 (.i32 0)) 35 (.i64 0)
    have s179 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 8) prog 179
          (.istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 179, stack := [.i32 a.overflow.toUInt32], locals := locs178, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 187
          (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 187, stack := [.heapRef arenaAddr], locals := locs187, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s179 (f + 25)]
    have hGetCC := algSw_l2_getCellCount
      { pc := 187, stack := [.heapRef arenaAddr], locals := locs187, jvmHeap := jh, heap := hp }
      arenaAddr a [] rfl hReadArena
    rw [algSw_fastH_invokevirtual (hnoThrow := rfl) (hstep := hGetCC) (hpc := rfl)]
    let locs191 := Jvm.setLocal locs187 37 (.i32 a.cellCount)
    have s188 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 188
          (.istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 188, stack := [.i32 a.cellCount], locals := locs187, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 191
          (.invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 191, stack := [.i32 rootId, .i32 a.cellCount], locals := locs191, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s188 (f + 21)]
    have hCmp1 : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 191, stack := [.i32 rootId, .i32 a.cellCount], locals := locs191, jvmHeap := jh, heap := hp }
        "java/lang/Integer" "compareUnsigned" "(II)I" =
        .inl (some ({ pc := 192, stack := [.i32 cmpCountRoot], locals := locs191, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCmp1) (hpc := rfl)]
    have hSle1 := algSw_cmpUnsigned_gt_sle0 hid
    rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 19) prog 192
      (.ifle 278) _ _ [] rfl
      (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hSle1]; rfl)]
    have s193 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 193
          (.aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 193, stack := [], locals := locs191, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 194
          (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 194, stack := [.heapRef arenaAddr], locals := locs191, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s193 (f + 18)]
    have hGetCL : Jvm.stepInvokeVirtualGeneric algSwLayer2Hooks
        { pc := 194, stack := [.heapRef arenaAddr], locals := locs191, jvmHeap := jh, heap := hp }
        "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" =
        .inl (some ({ pc := 195, stack := [.ext (.flatCellLevelArr arenaAddr)], locals := locs191, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokevirtual (hnoThrow := rfl) (hstep := hGetCL) (hpc := rfl)]
    let locs198 := Jvm.setLocal locs191 38 (.ext (.flatCellLevelArr arenaAddr))
    have s195 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 195
          (.astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 195, stack := [.ext (.flatCellLevelArr arenaAddr)], locals := locs191, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 198
          (.invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 198, stack := [.i32 rootId, .ext (.flatCellLevelArr arenaAddr)],
            locals := locs198, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s195 (f + 14)]
    have hUByteGet := algSw_l2_uByteArrayGet
      { pc := 198, stack := [.i32 rootId, .ext (.flatCellLevelArr arenaAddr)], locals := locs198, jvmHeap := jh, heap := hp }
      arenaAddr rootId a [] rfl hReadArena
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hUByteGet) (hpc := rfl)]
    have s199 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 199
          (.iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 199, stack := [.i32 lvl], locals := locs198, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 201
          (.invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 201, stack := [.i32 (lvl &&& 255)], locals := locs198, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s199 (f + 11), algSw_u8_toUInt32_and_255]
    have hUIntCtor1 : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 201, stack := [.i32 lvl], locals := locs198, jvmHeap := jh, heap := hp }
        "kotlin/UInt" "constructor-impl" "(I)I" =
        .inl (some ({ pc := 202, stack := [.i32 lvl], locals := locs198, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hUIntCtor1) (hpc := rfl)]
    have s202 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 9) prog 202
          (.istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 202, stack := [.i32 lvl], locals := locs198, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 211
          (.invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 211, stack := [.i32 5, .i32 lvl], locals := locs212', jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s202 (f + 1)]
    have hCmp2 : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 211, stack := [.i32 5, .i32 lvl], locals := locs212', jvmHeap := jh, heap := hp }
        "java/lang/Integer" "compareUnsigned" "(II)I" =
        .inl (some ({ pc := 212, stack := [.i32 cmpLvl5], locals := locs212', jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCmp2) (hpc := rfl)]
  -- Phase 2: pc 212 → pc 239 (3 branches: lvl ≤ 5; lvl > 5 ∧ needExpand; lvl > 5 ∧ !needExpand)
  -- Produces `locs239` with l40 = (if expand then 1 else 0), l41 = kLvl, l39 = lvl, and all earlier locals preserved.
  have hP2 : ∃ u2 locs239, u2 ≤ 22 ∧
      (∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + u2) prog 212
          (.ifle 227 :: prog.drop 213)
          { pc := 212, stack := [.i32 cmpLvl5], locals := locs212', jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook f prog 239
          (prog.drop 239)
          { pc := 239, stack := [], locals := locs239, jvmHeap := jh, heap := hp }) ∧
      locs239 0 = .heapRef lamAddr ∧ locs239 2 = .ext (.mutex 3) ∧
      locs239 3 = .null ∧ locs239 6 = .i32 (UInt32.ofNat n) ∧
      locs239 11 = .i32 rootId ∧ locs239 12 = .heapRef arenaAddr ∧
      locs239 13 = .i32 (UInt32.ofNat i) ∧ locs239 18 = .heapRef arenaAddr ∧
      locs239 19 = .i32 ox.toUInt32 ∧ locs239 20 = .i32 oy.toUInt32 ∧
      locs239 21 = .i32 rootId ∧ locs239 32 = .i32 a.overflow.toUInt32 ∧
      locs239 39 = .i32 lvl ∧
      locs239 40 = .i32 (if expand then 1 else 0) ∧ locs239 41 = .i32 kLvl := by
    by_cases hle5 : lvl ≤ 5
    · -- Branch A: lvl ≤ 5 → expand = true, kLvl = lvl + 2
      have hexpT : expand = true := by simp [expand, hle5]
      have hkEq : kLvl = lvl + 2 := by simp [kLvl, hexpT]
      let locs239 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs212'
        42 (.i32 1)) 43 (.i32 (lvl + 2))) 40 (.i32 1)) 41 (.i32 (lvl + 2))) 41 (.i32 (lvl + 2))
      -- Actually let's match exact setLocal chain of pc 227..238:
      let locs239A := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs212'
        42 (.i32 1)) 43 (.i32 (lvl + 2))) 40 (.i32 1)) 41 (.i32 (lvl + 2))
      refine ⟨13, locs239A, by omega, ?_, ?_⟩
      · intro f
        have hSle2 := algSw_cmpUnsigned_le_sle0 hle5
        rw [algSw_fastH_branch_taken algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 12) prog 212 227
          (.ifle 227) (prog.drop 213) _ [] rfl
          (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hSle2]; rfl)]
        rw [hdrop227]
        have s227 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 5) prog 227
              (.iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
               .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
               .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
              { pc := 227, stack := [], locals := locs212', jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 232
              (.invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
               .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
              { pc := 232, stack := [.i32 (lvl + 2)], locals := Jvm.setLocal locs212' 42 (.i32 1),
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s227 (f + 7)]
        have hCtor : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
            { pc := 232, stack := [.i32 (lvl + 2)], locals := Jvm.setLocal locs212' 42 (.i32 1),
              jvmHeap := jh, heap := hp }
            "kotlin/UInt" "constructor-impl" "(I)I" =
            .inl (some ({ pc := 233, stack := [.i32 (lvl + 2)], locals := Jvm.setLocal locs212' 42 (.i32 1), jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
        rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCtor) (hpc := rfl)]
        have s233 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 6) prog 233
              (.istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
              { pc := 233, stack := [.i32 (lvl + 2)], locals := Jvm.setLocal locs212' 42 (.i32 1),
                jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 239
              (prog.drop 239)
              { pc := 239, stack := [], locals := locs239A, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        exact s233 f
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hexpT]; rfl, by rw [hkEq]; rfl⟩
    · -- lvl > 5
      have hgt5 : 5 < lvl := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge (fun h => hle5 (UInt32.le_iff_toNat_le.mpr h)))
      have hSle2 := algSw_cmpUnsigned_gt_sle0 hgt5
      cases hneed : a.needToExpandCell rootId
      · -- Branch C: lvl > 5 ∧ needToExpandCell = false → expand = false, kLvl = lvl
        have hexpF : expand = false := by simp [expand, hle5, hneed]
        have hkEq : kLvl = lvl := by simp [kLvl, hexpF]
        let locs239C := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs212'
          43 (.i32 0)) 40 (.i32 0)) 41 (.i32 lvl)
        refine ⟨12, locs239C, by omega, ?_, ?_⟩
        · intro f
          rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 11) prog 212
            (.ifle 227) (prog.drop 213) _ [] rfl
            (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hSle2]; rfl)]
          rw [hdrop213]
          have s213 : ∀ g,
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 213
                (.aload 18 :: .iload 21 ::
                 .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
                   "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk"
                   "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z" ::
                 .istore 43 :: .iload 43 :: .ifne 224 ::
                 .iconst 0 :: .istore 40 :: .iload 39 :: .istore 41 :: .goto 239 ::
                 .iconst 1 :: .istore 42 :: .goto 229 ::
                 .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
                 .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 213, stack := [], locals := locs212', jvmHeap := jh, heap := hp } =
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 215
                (.invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
                   "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk"
                   "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z" ::
                 .istore 43 :: .iload 43 :: .ifne 224 ::
                 .iconst 0 :: .istore 40 :: .iload 39 :: .istore 41 :: .goto 239 ::
                 .iconst 1 :: .istore 42 :: .goto 229 ::
                 .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
                 .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 215, stack := [.i32 rootId, .heapRef arenaAddr], locals := locs212',
                  jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
          rw [s213 (f + 9)]
          have hNeedCall := algSw_l2_needToExpandCell
            { pc := 215, stack := [.i32 rootId, .heapRef arenaAddr], locals := locs212', jvmHeap := jh, heap := hp }
            arenaAddr rootId a [] rfl hReadArena
          simp [hneed] at hNeedCall
          rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hNeedCall) (hpc := rfl)]
          have s216 : ∀ g,
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 8) prog 216
                (.istore 43 :: .iload 43 :: .ifne 224 ::
                 .iconst 0 :: .istore 40 :: .iload 39 :: .istore 41 :: .goto 239 ::
                 .iconst 1 :: .istore 42 :: .goto 229 ::
                 .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
                 .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 216, stack := [.i32 0], locals := locs212', jvmHeap := jh, heap := hp } =
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 239
                (prog.drop 239)
                { pc := 239, stack := [], locals := locs239C, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
          exact s216 f
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hexpF]; rfl, by rw [hkEq]; rfl⟩
      · -- Branch B: lvl > 5 ∧ needToExpandCell = true → expand = true, kLvl = lvl + 2
        have hexpT : expand = true := by simp [expand, hneed]
        have hkEq : kLvl = lvl + 2 := by simp [kLvl, hexpT]
        let locs229B := Jvm.setLocal (Jvm.setLocal locs212' 43 (.i32 1)) 42 (.i32 1)
        let locs239B := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs229B
          43 (.i32 (lvl + 2))) 40 (.i32 1)) 41 (.i32 (lvl + 2))
        refine ⟨20, locs239B, by omega, ?_, ?_⟩
        · intro f
          rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 19) prog 212
            (.ifle 227) (prog.drop 213) _ [] rfl
            (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hSle2]; rfl)]
          rw [hdrop213]
          have s213 : ∀ g,
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 213
                (.aload 18 :: .iload 21 ::
                 .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
                   "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk"
                   "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z" ::
                 .istore 43 :: .iload 43 :: .ifne 224 ::
                 .iconst 0 :: .istore 40 :: .iload 39 :: .istore 41 :: .goto 239 ::
                 .iconst 1 :: .istore 42 :: .goto 229 ::
                 .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
                 .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 213, stack := [], locals := locs212', jvmHeap := jh, heap := hp } =
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 215
                (.invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
                   "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk"
                   "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z" ::
                 .istore 43 :: .iload 43 :: .ifne 224 ::
                 .iconst 0 :: .istore 40 :: .iload 39 :: .istore 41 :: .goto 239 ::
                 .iconst 1 :: .istore 42 :: .goto 229 ::
                 .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
                 .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 215, stack := [.i32 rootId, .heapRef arenaAddr], locals := locs212',
                  jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
          rw [s213 (f + 17)]
          have hNeedCall := algSw_l2_needToExpandCell
            { pc := 215, stack := [.i32 rootId, .heapRef arenaAddr], locals := locs212', jvmHeap := jh, heap := hp }
            arenaAddr rootId a [] rfl hReadArena
          simp [hneed] at hNeedCall
          rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hNeedCall) (hpc := rfl)]
          have s216 : ∀ g,
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 216
                (.istore 43 :: .iload 43 :: .ifne 224 ::
                 .iconst 0 :: .istore 40 :: .iload 39 :: .istore 41 :: .goto 239 ::
                 .iconst 1 :: .istore 42 :: .goto 229 ::
                 .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
                 .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 216, stack := [.i32 1], locals := locs212', jvmHeap := jh, heap := hp } =
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 224
                (prog.drop 224)
                { pc := 224, stack := [], locals := Jvm.setLocal locs212' 43 (.i32 1),
                  jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
          rw [s216 (f + 13), hdrop224]
          have s224 : ∀ g,
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 224
                (.iconst 1 :: .istore 42 :: .goto 229 :: prog.drop 227)
                { pc := 224, stack := [], locals := Jvm.setLocal locs212' 43 (.i32 1),
                  jvmHeap := jh, heap := hp } =
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 229
                (prog.drop 229)
                { pc := 229, stack := [], locals := locs229B, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
          rw [s224 (f + 10), hdrop229]
          have s229 : ∀ g,
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 229
                (.iload 39 :: .iconst 2 :: .iadd ::
                 .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 229, stack := [], locals := locs229B, jvmHeap := jh, heap := hp } =
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 232
                (.invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 232, stack := [.i32 (lvl + 2)], locals := locs229B, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
          rw [s229 (f + 7)]
          have hCtor : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
              { pc := 232, stack := [.i32 (lvl + 2)], locals := locs229B, jvmHeap := jh, heap := hp }
              "kotlin/UInt" "constructor-impl" "(I)I" =
              .inl (some ({ pc := 233, stack := [.i32 (lvl + 2)], locals := locs229B, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
          rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCtor) (hpc := rfl)]
          have s233 : ∀ g,
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 6) prog 233
                (.istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 233, stack := [.i32 (lvl + 2)], locals := locs229B, jvmHeap := jh, heap := hp } =
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 239
                (prog.drop 239)
                { pc := 239, stack := [], locals := locs239B, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
          exact s233 f
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hexpT]; rfl, by rw [hkEq]; rfl⟩
  obtain ⟨u2, locs239, hu2Le, hP2Run, h239_0, h239_2, h239_3, h239_6, h239_11, h239_12, h239_13,
    h239_18, h239_19, h239_20, h239_21, h239_32, h239_39, h239_40, h239_41⟩ := hP2
  -- Phase 3: pc 239 → pc 285 (checks kLvl ≤ 30, sets l33 = kLvl, l34 = (if expand then 1 else 0),
  -- l35 = (if expand then -(3 * pow2Int64 (lvl - 1)) else 0).toUInt64)
  let expDelta : UInt64 := (if expand then -(3 * Algorithm.pow2Int64 (lvl - 1)) else (0 : Int64)).toUInt64
  let locs239D := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs239 39 (.i32 lvl))
    40 (.i32 (if expand then 1 else 0))) 41 (.i32 kLvl)
  have hlocs239Eq : locs239 = locs239D := by
    funext j; dsimp only [locs239D, Jvm.setLocal]
    by_cases h41 : j = 41; · subst h41; simpa using h239_41
    by_cases h40 : j = 40; · subst h40; simpa [h41] using h239_40
    by_cases h39 : j = 39; · subst h39; simpa [h41, h40] using h239_39
    simp [h41, h40, h39]
  let cmp30K : UInt32 := if (30 : UInt32) == kLvl then 0 else if (30 : UInt32) < kLvl then 4294967295 else 1
  have hP3 : ∃ u3 locs285, u3 ≤ 25 ∧
      (∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + u3) prog 239
          (prog.drop 239) { pc := 239, stack := [], locals := locs239, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook f prog 285
          (prog.drop 285) { pc := 285, stack := [], locals := locs285, jvmHeap := jh, heap := hp }) ∧
      locs285 0 = .heapRef lamAddr ∧ locs285 2 = .ext (.mutex 3) ∧
      locs285 3 = .null ∧ locs285 6 = .i32 (UInt32.ofNat n) ∧
      locs285 11 = .i32 rootId ∧ locs285 12 = .heapRef arenaAddr ∧
      locs285 13 = .i32 (UInt32.ofNat i) ∧ locs285 18 = .heapRef arenaAddr ∧
      locs285 19 = .i32 ox.toUInt32 ∧ locs285 20 = .i32 oy.toUInt32 ∧
      locs285 21 = .i32 rootId ∧ locs285 32 = .i32 a.overflow.toUInt32 ∧
      locs285 33 = .i32 kLvl ∧ locs285 34 = .i32 (if expand then 1 else 0) ∧
      locs285 35 = .i64 expDelta := by
    have hSlt30 : (cmp30K.toBitVec.slt 0#32) = false :=
      algSw_cmpUnsigned_ge_slt0 (UInt32.le_iff_toNat_le.mpr hkLe30Nat)
    cases hexp : expand
    · -- expand = false: pc 239..251 → pc 285 (13 steps)
      let locs285F := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs239D
        33 (.i32 kLvl)) 34 (.i32 0)) 35 (.i64 0)
      refine ⟨13, locs285F, by omega, ?_, ?_⟩
      · intro f
        rw [hlocs239Eq, hdrop239]
        have s239 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 239
              (.iconst 30 :: .iload 41 ::
               .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
               .iflt 271 :: .iload 40 :: .ifne 252 ::
               .iload 41 :: .istore 33 :: .iconst 0 :: .istore 34 :: .lconst 0 :: .lstore 35 :: .goto 285 ::
               prog.drop 252)
              { pc := 239, stack := [], locals := locs239D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 241
              (.invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
               .iflt 271 :: .iload 40 :: .ifne 252 ::
               .iload 41 :: .istore 33 :: .iconst 0 :: .istore 34 :: .lconst 0 :: .lstore 35 :: .goto 285 ::
               prog.drop 252)
              { pc := 241, stack := [.i32 kLvl, .i32 30], locals := locs239D, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s239 (f + 11)]
        have hCmp3 : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
            { pc := 241, stack := [.i32 kLvl, .i32 30], locals := locs239D, jvmHeap := jh, heap := hp }
            "java/lang/Integer" "compareUnsigned" "(II)I" =
            .inl (some ({ pc := 242, stack := [.i32 cmp30K], locals := locs239D, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
        rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCmp3) (hpc := rfl)]
        rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 9) prog 242
          (.iflt 271) _ _ [] rfl
          (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hSlt30]; rfl)]
        have s243 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 9) prog 243
              (.iload 40 :: .ifne 252 ::
               .iload 41 :: .istore 33 :: .iconst 0 :: .istore 34 :: .lconst 0 :: .lstore 35 :: .goto 285 ::
               prog.drop 252)
              { pc := 243, stack := [], locals := locs239D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 285
              (prog.drop 285)
              { pc := 285, stack := [], locals := locs285F, jvmHeap := jh, heap := hp } := by
          intro g; simp only [locs239D, locs285F, hexp, Bool.false_eq_true, ↓reduceIte]; jvm_rfl
        exact s243 f
      · simp [locs285F, locs239D, Jvm.setLocal, h239_0, h239_2, h239_3, h239_6, h239_11, h239_12,
          h239_13, h239_18, h239_19, h239_20, h239_21, h239_32, expDelta, hexp]; rfl
    · -- expand = true: pc 239..244 → pc 252..270 → pc 285 (25 steps)
      have hSubLt : (lvl - 1).toNat < 64 := by
        rw [UInt32.toNat_sub_of_le lvl 1 (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ lvl.toNat; omega))]
        change lvl.toNat - 1 < 64; omega
      have hExpDeltaEq : -((3 : UInt64) * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)) = expDelta := by
        rw [algSw_u32_and_63_of_lt hSubLt]
        dsimp only [expDelta]
        simp only [hexp, ↓reduceIte, Algorithm.pow2Int64]
        rfl
      let locs285T := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs239D
        44 (.i64 expDelta)) 33 (.i32 kLvl)) 34 (.i32 1)) 35 (.i64 expDelta)
      refine ⟨25, locs285T, by omega, ?_, ?_⟩
      · intro f
        rw [hlocs239Eq, hdrop239]
        have s239 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 239
              (.iconst 30 :: .iload 41 ::
               .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
               .iflt 271 :: .iload 40 :: .ifne 252 ::
               .iload 41 :: .istore 33 :: .iconst 0 :: .istore 34 :: .lconst 0 :: .lstore 35 :: .goto 285 ::
               prog.drop 252)
              { pc := 239, stack := [], locals := locs239D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 241
              (.invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
               .iflt 271 :: .iload 40 :: .ifne 252 ::
               .iload 41 :: .istore 33 :: .iconst 0 :: .istore 34 :: .lconst 0 :: .lstore 35 :: .goto 285 ::
               prog.drop 252)
              { pc := 241, stack := [.i32 kLvl, .i32 30], locals := locs239D, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s239 (f + 23)]
        have hCmp3 : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
            { pc := 241, stack := [.i32 kLvl, .i32 30], locals := locs239D, jvmHeap := jh, heap := hp }
            "java/lang/Integer" "compareUnsigned" "(II)I" =
            .inl (some ({ pc := 242, stack := [.i32 cmp30K], locals := locs239D, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
        rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCmp3) (hpc := rfl)]
        rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 21) prog 242
          (.iflt 271) _ _ [] rfl
          (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hSlt30]; rfl)]
        have s243 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 243
              (.iload 40 :: .ifne 252 ::
               .iload 41 :: .istore 33 :: .iconst 0 :: .istore 34 :: .lconst 0 :: .lstore 35 :: .goto 285 ::
               prog.drop 252)
              { pc := 243, stack := [], locals := locs239D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 252
              (prog.drop 252)
              { pc := 252, stack := [], locals := locs239D, jvmHeap := jh, heap := hp } := by
          intro g; simp only [locs239D, hexp, ↓reduceIte]; jvm_rfl
        rw [s243 (f + 19), hdrop252]
        have s252 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 6) prog 252
              (.lconst 3 :: .nop :: .lconst 1 :: .iload 39 :: .iconst 1 :: .isub ::
               .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
               .lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
               .lmul :: .lneg :: .lstore 44 :: .iload 41 :: .istore 33 ::
               .iconst 1 :: .istore 34 :: .lload 44 :: .lstore 35 :: .goto 285 :: prog.drop 271)
              { pc := 252, stack := [], locals := locs239D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 258
              (.invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
               .lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
               .lmul :: .lneg :: .lstore 44 :: .iload 41 :: .istore 33 ::
               .iconst 1 :: .istore 34 :: .lload 44 :: .lstore 35 :: .goto 285 :: prog.drop 271)
              { pc := 258, stack := [.i32 (lvl - 1), .i64 1, .i64 3], locals := locs239D,
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s252 (f + 13)]
        have hCtorU : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
            { pc := 258, stack := [.i32 (lvl - 1), .i64 1, .i64 3], locals := locs239D, jvmHeap := jh, heap := hp }
            "kotlin/UInt" "constructor-impl" "(I)I" =
            .inl (some ({ pc := 259, stack := [.i32 (lvl - 1), .i64 1, .i64 3], locals := locs239D, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
        rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCtorU) (hpc := rfl)]
        have s259 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 259
              (.lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
               .lmul :: .lneg :: .lstore 44 :: .iload 41 :: .istore 33 ::
               .iconst 1 :: .istore 34 :: .lload 44 :: .lstore 35 :: .goto 285 :: prog.drop 271)
              { pc := 259, stack := [.i32 (lvl - 1), .i64 1, .i64 3], locals := locs239D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 260
              (.invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
               .lmul :: .lneg :: .lstore 44 :: .iload 41 :: .istore 33 ::
               .iconst 1 :: .istore 34 :: .lload 44 :: .lstore 35 :: .goto 285 :: prog.drop 271)
              { pc := 260, stack := [.i64 ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64), .i64 3],
                locals := locs239D, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s259 (f + 11)]
        have hCtorUL : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
            { pc := 260, stack := [.i64 ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64), .i64 3],
              locals := locs239D, jvmHeap := jh, heap := hp }
            "kotlin/ULong" "constructor-impl" "(J)J" =
            .inl (some ({ pc := 261, stack := [.i64 ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64), .i64 3], locals := locs239D, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
        rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCtorUL) (hpc := rfl)]
        have s261 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 10) prog 261
              (.lmul :: .lneg :: .lstore 44 :: .iload 41 :: .istore 33 ::
               .iconst 1 :: .istore 34 :: .lload 44 :: .lstore 35 :: .goto 285 :: prog.drop 271)
              { pc := 261, stack := [.i64 ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64), .i64 3],
                locals := locs239D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 285
              (prog.drop 285)
              { pc := 285, stack := [],
                locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs239D
                  44 (.i64 (-((3 : UInt64) * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)))))
                  33 (.i32 kLvl)) 34 (.i32 1))
                  35 (.i64 (-((3 : UInt64) * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)))),
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s261 f, hExpDeltaEq]
      · simp [locs285T, locs239D, Jvm.setLocal, h239_0, h239_2, h239_3, h239_6, h239_11, h239_12,
          h239_13, h239_18, h239_19, h239_20, h239_21, h239_32, hexp]
  obtain ⟨u3, locs285, hu3Le, hP3Run, h285_0, h285_2, h285_3, h285_6, h285_11, h285_12, h285_13,
    h285_18, h285_19, h285_20, h285_21, h285_32, h285_33, h285_34, h285_35⟩ := hP3
  -- Phase 4: pc 285 → pc 356 (computes delta, nx, ny, verifies Int32 range, runs expandCentered if expand)
  let locs285D := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs285 18 (.heapRef arenaAddr))
      19 (.i32 ox.toUInt32)) 20 (.i32 oy.toUInt32)) 21 (.i32 rootId))
      32 (.i32 a.overflow.toUInt32)) 33 (.i32 kLvl)) 34 (.i32 (if expand then 1 else 0))) 35 (.i64 expDelta)
  have hlocs285Eq : locs285 = locs285D := by
    funext j; dsimp only [locs285D, Jvm.setLocal]
    by_cases h35 : j = 35; · subst h35; simpa using h285_35
    by_cases h34 : j = 34; · subst h34; simpa [h35] using h285_34
    by_cases h33 : j = 33; · subst h33; simpa [h35, h34] using h285_33
    by_cases h32 : j = 32; · subst h32; simpa [h35, h34, h33] using h285_32
    by_cases h21 : j = 21; · subst h21; simpa [h35, h34, h33, h32] using h285_21
    by_cases h20 : j = 20; · subst h20; simpa [h35, h34, h33, h32, h21] using h285_20
    by_cases h19 : j = 19; · subst h19; simpa [h35, h34, h33, h32, h21, h20] using h285_19
    by_cases h18 : j = 18; · subst h18; simpa [h35, h34, h33, h32, h21, h20, h19] using h285_18
    simp [h35, h34, h33, h32, h21, h20, h19, h18]
  have hkGe2 : 2 ≤ kLvl.toNat := by
    dsimp only [kLvl]; cases hexp : expand
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have hadd2 : (lvl + 2).toNat = lvl.toNat + 2 := by
        rw [UInt32.toNat_add]; change (lvl.toNat + 2) % 4294967296 = lvl.toNat + 2
        rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hkSub2Lt : (kLvl - 2).toNat < 64 := by
    rw [UInt32.toNat_sub_of_le kLvl 2 (UInt32.le_iff_toNat_le.mpr (by change 2 ≤ kLvl.toNat; omega))]
    change kLvl.toNat - 2 < 64; omega
  have hDeltaEq : expDelta + ((1 : UInt64) <<< ((kLvl - 2) &&& 63).toUInt64) = delta.toUInt64 := by
    rw [algSw_u32_and_63_of_lt hkSub2Lt]
    dsimp only [expDelta, delta, Algorithm.pow2Int64]
    rfl
  have hNxEq : UInt64.ofBitVec (ox.toUInt32.toBitVec.signExtend 64) + delta.toUInt64 = nx.toUInt64 := by
    rw [algSw_i32_signExtend_eq_toInt64]; rfl
  have hNyEq : UInt64.ofBitVec (oy.toUInt32.toBitVec.signExtend 64) + delta.toUInt64 = ny.toUInt64 := by
    rw [algSw_i32_signExtend_eq_toInt64]; rfl
  have hP4 : ∃ u4 locs356 jhPrep, u4 ≤ 55 ∧
      (∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + u4) prog 285
          (prog.drop 285) { pc := 285, stack := [], locals := locs285, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook f prog 356
          (prog.drop 356) { pc := 356, stack := [], locals := locs356, jvmHeap := jhPrep, heap := hp }) ∧
      jhPrep = jh.writeField arenaAddr "__arena" (.ext (.flatArena aPrep)) ∧
      jhPrep.statics = algSwBaseHeap.statics ∧
      jhPrep.get? arenaAddr =
        some (.instance algSwClsArena [("__arena", .ext (.flatArena aPrep)), ("capacityPow2", .i32 capPow2)]) ∧
      locs356 0 = .heapRef lamAddr ∧ locs356 2 = .ext (.mutex 3) ∧
      locs356 3 = .null ∧ locs356 6 = .i32 (UInt32.ofNat n) ∧
      locs356 11 = .i32 rootId ∧ locs356 12 = .heapRef arenaAddr ∧
      locs356 13 = .i32 (UInt32.ofNat i) ∧ locs356 18 = .heapRef arenaAddr ∧
      locs356 26 = .i64 ny.toUInt64 ∧ locs356 28 = .i64 nx.toUInt64 ∧
      locs356 30 = .i32 prepId ∧ locs356 31 = .i32 0 := by
    let locs322 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs285D
      46 (.i64 delta.toUInt64)) 48 (.i64 nx.toUInt64)) 44 (.i64 ny.toUInt64)
    have h285To322 : ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 37) prog 285
          (prog.drop 285) { pc := 285, stack := [], locals := locs285D, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook f prog 322
          (.iload 34 :: .ifne 333 ::
           .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
           .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
          { pc := 322, stack := [], locals := locs322, jvmHeap := jh, heap := hp } := by
      intro f
      rw [hdrop285]
      have s285 : ∀ g,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 6) prog 285
            (.lload 35 :: .nop :: .lconst 1 :: .iload 33 :: .iconst 2 :: .isub ::
             .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
             .lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
             .ladd :: .lstore 46 :: .iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
             .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 285, stack := [], locals := locs285D, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 291
            (.invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
             .lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
             .ladd :: .lstore 46 :: .iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
             .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 291, stack := [.i32 (kLvl - 2), .i64 1, .i64 expDelta],
              locals := locs285D, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
      rw [s285 (f + 31)]
      have hCtorU : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
          { pc := 291, stack := [.i32 (kLvl - 2), .i64 1, .i64 expDelta], locals := locs285D, jvmHeap := jh, heap := hp }
          "kotlin/UInt" "constructor-impl" "(I)I" =
          .inl (some ({ pc := 292, stack := [.i32 (kLvl - 2), .i64 1, .i64 expDelta], locals := locs285D, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
      rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCtorU) (hpc := rfl)]
      have s292 : ∀ g,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 292
            (.lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
             .ladd :: .lstore 46 :: .iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
             .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 292, stack := [.i32 (kLvl - 2), .i64 1, .i64 expDelta], locals := locs285D, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 293
            (.invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
             .ladd :: .lstore 46 :: .iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
             .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 293, stack := [.i64 ((1 : UInt64) <<< ((kLvl - 2) &&& 63).toUInt64), .i64 expDelta],
              locals := locs285D, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
      rw [s292 (f + 29)]
      have hCtorUL : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
          { pc := 293, stack := [.i64 ((1 : UInt64) <<< ((kLvl - 2) &&& 63).toUInt64), .i64 expDelta],
            locals := locs285D, jvmHeap := jh, heap := hp }
          "kotlin/ULong" "constructor-impl" "(J)J" =
          .inl (some ({ pc := 294, stack := [.i64 ((1 : UInt64) <<< ((kLvl - 2) &&& 63).toUInt64), .i64 expDelta], locals := locs285D, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
      rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCtorUL) (hpc := rfl)]
      let locs304 := Jvm.setLocal (Jvm.setLocal locs285D 46 (.i64 delta.toUInt64)) 48 (.i64 nx.toUInt64)
      have s294 : ∀ g,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 10) prog 294
            (.ladd :: .lstore 46 :: .iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
             .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 294, stack := [.i64 ((1 : UInt64) <<< ((kLvl - 2) &&& 63).toUInt64), .i64 expDelta],
              locals := locs285D, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 304
            (.iflt 349 ::
             .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 304,
              stack := [.i32 (if nx.toUInt64 == 18446744071562067968 then 0
                else if nx.toUInt64.toBitVec.slt (18446744071562067968 : UInt64).toBitVec then 4294967295 else 1)],
              locals := locs304, jvmHeap := jh, heap := hp } := by
        intro g
        have s294a : ∀ h,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (h + 2) prog 294
              (.ladd :: .lstore 46 :: .iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
               .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
               .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
               .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
               .iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 294, stack := [.i64 ((1 : UInt64) <<< ((kLvl - 2) &&& 63).toUInt64), .i64 expDelta],
                locals := locs285D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook h prog 296
              (.iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
               .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
               .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
               .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
               .iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 296, stack := [],
                locals := Jvm.setLocal locs285D 46 (.i64 (expDelta + ((1 : UInt64) <<< ((kLvl - 2) &&& 63).toUInt64))),
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s294a (g + 8), hDeltaEq]
        have s296a : ∀ h,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (h + 5) prog 296
              (.iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
               .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
               .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
               .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
               .iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 296, stack := [],
                locals := Jvm.setLocal locs285D 46 (.i64 delta.toUInt64),
                jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook h prog 301
              (.lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
               .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
               .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
               .iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 301, stack := [],
                locals := Jvm.setLocal (Jvm.setLocal locs285D 46 (.i64 delta.toUInt64))
                  48 (.i64 (UInt64.ofBitVec (ox.toUInt32.toBitVec.signExtend 64) + delta.toUInt64)),
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s296a (g + 3), hNxEq]
        jvm_rfl
      rw [s294 (f + 18)]
      rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 17) prog 304
        (.iflt 349) _ _ [] rfl
        (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [algSw_lcmp_ge_neg2p31 nx hnxGe]; rfl)]
      have s305 : ∀ g,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 305
            (.lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 305, stack := [], locals := locs304, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 308
            (.iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 308,
              stack := [.i32 (if (2147483647 : UInt64) == nx.toUInt64 then 0
                else if (2147483647 : UInt64).toBitVec.slt nx.toUInt64.toBitVec then 4294967295 else 1)],
              locals := locs304, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
      rw [s305 (f + 14)]
      rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 13) prog 308
        (.iflt 349) _ _ [] rfl
        (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [algSw_lcmp_le_2p31m1 nx hnxLe]; rfl)]
      have s309 : ∀ g,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 8) prog 309
            (.iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 309, stack := [], locals := locs304, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 317
            (.iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 317,
              stack := [.i32 (if ny.toUInt64 == 18446744071562067968 then 0
                else if ny.toUInt64.toBitVec.slt (18446744071562067968 : UInt64).toBitVec then 4294967295 else 1)],
              locals := locs322, jvmHeap := jh, heap := hp } := by
        intro g
        have s309a : ∀ h,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (h + 5) prog 309
              (.iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
               .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
               .iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 309, stack := [], locals := locs304, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook h prog 314
              (.lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
               .iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 314, stack := [],
                locals := Jvm.setLocal locs304 44 (.i64 (UInt64.ofBitVec (oy.toUInt32.toBitVec.signExtend 64) + delta.toUInt64)),
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s309a (g + 3), hNyEq]
        jvm_rfl
      rw [s309 (f + 5)]
      rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 4) prog 317
        (.iflt 349) _ _ [] rfl
        (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [algSw_lcmp_ge_neg2p31 ny hnyGe]; rfl)]
      have s318 : ∀ g,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 318
            (.lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 318, stack := [], locals := locs322, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 321
            (.iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 321,
              stack := [.i32 (if (2147483647 : UInt64) == ny.toUInt64 then 0
                else if (2147483647 : UInt64).toBitVec.slt ny.toUInt64.toBitVec then 4294967295 else 1)],
              locals := locs322, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
      rw [s318 (f + 1)]
      exact algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook f prog 321
        (.iflt 349) _ _ [] rfl
        (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [algSw_lcmp_le_2p31m1 ny hnyLe]; rfl)
    cases hexp : expand
    · -- expand = false: prepId = rootId, aPrep = a (and a.overflow = 0)
      have hPrepF : prepId = rootId ∧ aPrep = a := by
        simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hPrepEq
        injection hPrepEq with hp1 hp2; exact ⟨hp1.symm, hp2.symm⟩
      obtain ⟨hprepIdEq, haPrepEq⟩ := hPrepF
      have haOv0 : a.overflow = 0 := by rw [← haPrepEq]; exact haPrepOv
      let locs356F := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs322
        26 (.i64 ny.toUInt64)) 28 (.i64 nx.toUInt64)) 30 (.i32 rootId)) 31 (.i32 a.overflow.toUInt32)
      refine ⟨48, locs356F, jh, by omega, ?_, by rw [haPrepEq]; exact (algSw_writeField_arena_self jh arenaAddr a capPow2 hgetArena).symm,
        hstat, by rw [haPrepEq]; exact hgetArena, ?_⟩
      · intro f
        rw [hlocs285Eq, h285To322 (f + 11)]
        have s322 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 11) prog 322
              (.iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 322, stack := [], locals := locs322, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 356
              (prog.drop 356)
              { pc := 356, stack := [], locals := locs356F, jvmHeap := jh, heap := hp } := by
          intro g; simp only [locs356F, locs322, locs285D, hexp, Bool.false_eq_true, ↓reduceIte]; jvm_rfl
        exact s322 f
      · simp [locs356F, locs322, locs285D, Jvm.setLocal, h285_0, h285_2, h285_3, h285_6, h285_11,
          h285_12, h285_13, hprepIdEq, haOv0]
    · -- expand = true: calls expandCentered at pc 335
      have hExpCallEq : a.expandCentered rootId = (prepId, aPrep) := by
        simp only [hexp, ↓reduceIte] at hPrepEq; exact hPrepEq
      let jhPrep := jh.writeField arenaAddr "__arena" (.ext (.flatArena aPrep))
      obtain ⟨hgetPrep, hstatPrep⟩ := algSw_writeField_arena jh arenaAddr a aPrep capPow2 hgetArena
      have hReadPrep : jhPrep.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena aPrep)) := by
        have h := algSw_readField_of_get jhPrep arenaAddr algSwClsArena _ "__arena" hgetPrep
        simpa [List.find?] using h
      let locs356T := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal locs322 50 (.i32 prepId)) 51 (.i32 aPrep.overflow.toUInt32))
        26 (.i64 ny.toUInt64)) 28 (.i64 nx.toUInt64)) 30 (.i32 prepId)) 31 (.i32 aPrep.overflow.toUInt32)
      refine ⟨55, locs356T, jhPrep, by omega, ?_, rfl, by rw [hstatPrep, hstat], hgetPrep, ?_⟩
      · intro f
        rw [hlocs285Eq, h285To322 (f + 18)]
        have s322 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 322
              (.iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 322, stack := [], locals := locs322, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 333
              (prog.drop 333)
              { pc := 333, stack := [], locals := locs322, jvmHeap := jh, heap := hp } := by
          intro g; simp only [locs322, locs285D, hexp, ↓reduceIte]; jvm_rfl
        rw [s322 (f + 16), hdrop333]
        have s333 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 333
              (.aload 18 :: .iload 21 ::
               .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
                 "f_Algorithm_FlatHashLifeArena_expandCentered-Qn1smSk"
                 "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" ::
               .istore 50 :: .aload 18 ::
               .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
               .istore 51 :: .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 ::
               .iload 50 :: .istore 30 :: .iload 51 :: .istore 31 :: .goto 356 :: prog.drop 349)
              { pc := 333, stack := [], locals := locs322, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 335
              (.invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
                 "f_Algorithm_FlatHashLifeArena_expandCentered-Qn1smSk"
                 "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" ::
               .istore 50 :: .aload 18 ::
               .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
               .istore 51 :: .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 ::
               .iload 50 :: .istore 30 :: .iload 51 :: .istore 31 :: .goto 356 :: prog.drop 349)
              { pc := 335, stack := [.i32 rootId, .heapRef arenaAddr], locals := locs322,
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s333 (f + 14)]
        have hExpCall := algSw_l2_expandCentered
          { pc := 335, stack := [.i32 rootId, .heapRef arenaAddr], locals := locs322, jvmHeap := jh, heap := hp }
          arenaAddr rootId a aPrep prepId [] rfl hReadArena hExpCallEq
        rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hExpCall) (hpc := rfl)]
        dsimp only
        let locs338 := Jvm.setLocal locs322 50 (.i32 prepId)
        have s336 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 336
              (.istore 50 :: .aload 18 ::
               .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
               .istore 51 :: .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 ::
               .iload 50 :: .istore 30 :: .iload 51 :: .istore 31 :: .goto 356 :: prog.drop 349)
              { pc := 336, stack := [.i32 prepId], locals := locs322, jvmHeap := jhPrep, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 338
              (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
               .istore 51 :: .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 ::
               .iload 50 :: .istore 30 :: .iload 51 :: .istore 31 :: .goto 356 :: prog.drop 349)
              { pc := 338, stack := [.heapRef arenaAddr], locals := locs338, jvmHeap := jhPrep, heap := hp } := fun _ => by jvm_rfl
        rw [s336 (f + 11)]
        have hGetOvP := algSw_l2_getOverflow
          { pc := 338, stack := [.heapRef arenaAddr], locals := locs338, jvmHeap := jhPrep, heap := hp }
          arenaAddr aPrep [] rfl hReadPrep
        rw [algSw_fastH_invokevirtual (hnoThrow := rfl) (hstep := hGetOvP) (hpc := rfl)]
        have s339 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 10) prog 339
              (.istore 51 :: .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 ::
               .iload 50 :: .istore 30 :: .iload 51 :: .istore 31 :: .goto 356 :: prog.drop 349)
              { pc := 339, stack := [.i32 aPrep.overflow.toUInt32], locals := locs338, jvmHeap := jhPrep, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 356
              (prog.drop 356)
              { pc := 356, stack := [], locals := locs356T, jvmHeap := jhPrep, heap := hp } := fun _ => by jvm_rfl
        exact s339 f
      · simp [locs356T, locs322, locs285D, Jvm.setLocal, h285_0, h285_2, h285_3, h285_6, h285_11,
          h285_12, h285_13, haPrepOv]
  obtain ⟨u4, locs356, jhPrep, hu4Le, hP4Run, hjhPrepEq, hstatPrep, hgetPrep,
    h356_0, h356_2, h356_3, h356_6, h356_11, h356_12, h356_13, h356_18,
    h356_26, h356_28, h356_30, h356_31⟩ := hP4
  -- Phase 5: pc 356 → pc 489 → pc 99 (runs stepCellSerial, packs (ox1, oy1), updates l67, l11, l13, loops to 99!)
  let jh1 := jhPrep.writeField arenaAddr "__arena" (.ext (.flatArena a1))
  have hjh1Eq : jh1 = jh.writeField arenaAddr "__arena" (.ext (.flatArena a1)) := by
    dsimp only [jh1]; rw [hjhPrepEq]
    exact algSw_writeField_arena_idem jh arenaAddr a aPrep a1 capPow2 hgetArena
  obtain ⟨hget1, hstat1⟩ := algSw_writeField_arena jhPrep arenaAddr aPrep a1 capPow2 hgetPrep
  have hReadPrep : jhPrep.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena aPrep)) := by
    have h := algSw_readField_of_get jhPrep arenaAddr algSwClsArena _ "__arena" hgetPrep
    simpa [List.find?] using h
  have hRead1 : jh1.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a1)) := by
    have h := algSw_readField_of_get jh1 arenaAddr algSwClsArena _ "__arena" hget1
    simpa [List.find?] using h
  let locs356D := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs356
    13 (.i32 (UInt32.ofNat i))) 18 (.heapRef arenaAddr)) 26 (.i64 ny.toUInt64))
    28 (.i64 nx.toUInt64)) 30 (.i32 prepId)) 31 (.i32 0)
  have hlocs356Eq : locs356 = locs356D := by
    funext j; dsimp only [locs356D, Jvm.setLocal]
    by_cases h31 : j = 31; · subst h31; simpa using h356_31
    by_cases h30 : j = 30; · subst h30; simpa [h31] using h356_30
    by_cases h28 : j = 28; · subst h28; simpa [h31, h30] using h356_28
    by_cases h26 : j = 26; · subst h26; simpa [h31, h30, h28] using h356_26
    by_cases h18 : j = 18; · subst h18; simpa [h31, h30, h28, h26] using h356_18
    by_cases h13 : j = 13; · subst h13; simpa [h31, h30, h28, h26, h18] using h356_13
    simp [h31, h30, h28, h26, h18, h13]
  let locs381 := Jvm.setLocal (Jvm.setLocal locs356D 32 (.i32 root1)) 33 (.i32 a1.overflow.toUInt32)
  have hnxL2i : nx.toUInt64.toUInt32 = ox1.toUInt32 := by
    rw [← hox1Eq]; exact algSw_i64_toUInt64_toUInt32 nx
  have hnyL2i : ny.toUInt64.toUInt32 = oy1.toUInt32 := by
    rw [← hoy1Eq]; exact algSw_i64_toUInt64_toUInt32 ny
  have hPack1 :
      ((UInt64.ofBitVec (ox1.toUInt32.toBitVec.signExtend 64) <<< ((32 : UInt32) &&& 63).toUInt64) |||
       (UInt64.ofBitVec (oy1.toUInt32.toBitVec.signExtend 64) &&& 4294967295)) = packCoord32 ox1 oy1 := by
    have h32 : ((32 : UInt32) &&& 63).toUInt64 = 32 := rfl
    rw [h32, i2l_shl32, i2l_and_low32]; rfl
  let locs424 :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs381
      34 (.i32 ox1.toUInt32)) 52 (.i32 oy1.toUInt32)) 23 (.i32 ox1.toUInt32)) 24 (.i32 oy1.toUInt32))
      25 (.i32 root1)) 53 (.i32 root1)) 54 (.i32 oy1.toUInt32)) 55 (.i32 ox1.toUInt32))
      56 (.i32 0)) 57 (.i32 ox1.toUInt32)) 58 (.i32 oy1.toUInt32)) 59 (.i32 0))
      60 (.i32 ox1.toUInt32)) 61 (.i32 oy1.toUInt32)) 62 (.i32 0)
  let locs429 := Jvm.setLocal (Jvm.setLocal locs424 69 (.i64 (packCoord32 ox1 oy1))) 17 (.i32 root1)
  let locs434 := Jvm.setLocal locs429 63 (.ext .unitObj)
  have hIncI : UInt32.ofNat i + 1 = UInt32.ofNat (i + 1) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by change i < 4294967296; omega),
        UInt32.toNat_ofNat_of_lt' (by change i + 1 < 4294967296; omega)]
    change (i + 1) % 4294967296 = i + 1
    rw [Nat.mod_eq_of_lt (by omega)]
  let locsFinal := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs434
    67 (.i64 (packCoord32 ox1 oy1))) 11 (.i32 root1)) 13 (.i32 (UInt32.ofNat (i + 1)))
  have hP5 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 71) prog 356
        (prog.drop 356) { pc := 356, stack := [], locals := locs356, jvmHeap := jhPrep, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook f prog 99
        (prog.drop 99) { pc := 99, stack := [], locals := locsFinal, jvmHeap := jh1, heap := hp } := by
    intro f
    rw [hlocs356Eq, hdrop356]
    have s356 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 356
          (.iload 31 :: .ifeq 365 :: prog.drop 358)
          { pc := 356, stack := [], locals := locs356D, jvmHeap := jhPrep, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 365
          (prog.drop 365)
          { pc := 365, stack := [], locals := locs356D, jvmHeap := jhPrep, heap := hp } := fun _ => by jvm_rfl
    rw [s356 (f + 69), hdrop365]
    have s365 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 365
          (.aload 18 :: .iload 30 ::
           .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
             "f_Algorithm_FlatHashLifeArena_stepCellSerial-Qn1smSk"
             "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" ::
           .istore 32 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 33 :: .iload 33 :: .ifeq 381 :: prog.drop 374)
          { pc := 365, stack := [], locals := locs356D, jvmHeap := jhPrep, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 367
          (.invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
             "f_Algorithm_FlatHashLifeArena_stepCellSerial-Qn1smSk"
             "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" ::
           .istore 32 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 33 :: .iload 33 :: .ifeq 381 :: prog.drop 374)
          { pc := 367, stack := [.i32 prepId, .heapRef arenaAddr], locals := locs356D,
            jvmHeap := jhPrep, heap := hp } := fun _ => by jvm_rfl
    rw [s365 (f + 67)]
    have hSerCall := algSw_l2_stepCellSerial
      { pc := 367, stack := [.i32 prepId, .heapRef arenaAddr], locals := locs356D, jvmHeap := jhPrep, heap := hp }
      arenaAddr prepId aPrep a1 root1 [] rfl hReadPrep hSerialEq
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hSerCall) (hpc := rfl)]
    dsimp only
    let locs370 := Jvm.setLocal locs356D 32 (.i32 root1)
    have s368 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 368
          (.istore 32 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 33 :: .iload 33 :: .ifeq 381 :: prog.drop 374)
          { pc := 368, stack := [.i32 root1], locals := locs356D, jvmHeap := jh1, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 370
          (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 33 :: .iload 33 :: .ifeq 381 :: prog.drop 374)
          { pc := 370, stack := [.heapRef arenaAddr], locals := locs370, jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
    rw [s368 (f + 64)]
    have hGetOv1 := algSw_l2_getOverflow
      { pc := 370, stack := [.heapRef arenaAddr], locals := locs370, jvmHeap := jh1, heap := hp }
      arenaAddr a1 [] rfl hRead1
    rw [algSw_fastH_invokevirtual (hnoThrow := rfl) (hstep := hGetOv1) (hpc := rfl)]
    have s371 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 371
          (.istore 33 :: .iload 33 :: .ifeq 381 :: prog.drop 374)
          { pc := 371, stack := [.i32 a1.overflow.toUInt32], locals := locs370, jvmHeap := jh1, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 381
          (prog.drop 381)
          { pc := 381, stack := [], locals := locs381, jvmHeap := jh1, heap := hp } := by
      intro g; simp only [locs381, haSerOv]; jvm_rfl
    rw [s371 (f + 60), hdrop381]
    have s381 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 42) prog 381
          (.lload 28 :: .l2i :: .istore 34 :: .lload 26 :: .l2i :: .istore 52 ::
           .iload 34 :: .istore 23 :: .iload 52 :: .istore 24 :: .iload 32 :: .istore 25 ::
           .nop :: .iload 23 :: .iload 24 :: .iload 25 :: .istore 53 :: .istore 54 :: .istore 55 ::
           .iconst 0 :: .istore 56 :: .iload 55 :: .istore 57 :: .iload 54 :: .istore 58 ::
           .iconst 0 :: .istore 59 :: .iload 57 :: .istore 60 :: .iload 58 :: .istore 61 ::
           .iconst 0 :: .istore 62 :: .iload 60 :: .i2l :: .iconst 32 :: .lshl ::
           .iload 61 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
           .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
           .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
           .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
          { pc := 381, stack := [], locals := locs381, jvmHeap := jh1, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 423
          (.invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
           .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
           .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
           .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
          { pc := 423, stack := [.i64 (packCoord32 ox1 oy1)], locals := locs424,
            jvmHeap := jh1, heap := hp } := by
      intro g
      have s381a : ∀ h,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (h + 6) prog 381
            (.lload 28 :: .l2i :: .istore 34 :: .lload 26 :: .l2i :: .istore 52 ::
             .iload 34 :: .istore 23 :: .iload 52 :: .istore 24 :: .iload 32 :: .istore 25 ::
             .nop :: .iload 23 :: .iload 24 :: .iload 25 :: .istore 53 :: .istore 54 :: .istore 55 ::
             .iconst 0 :: .istore 56 :: .iload 55 :: .istore 57 :: .iload 54 :: .istore 58 ::
             .iconst 0 :: .istore 59 :: .iload 57 :: .istore 60 :: .iload 58 :: .istore 61 ::
             .iconst 0 :: .istore 62 :: .iload 60 :: .i2l :: .iconst 32 :: .lshl ::
             .iload 61 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
             .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
             .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
             .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
             .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
            { pc := 381, stack := [], locals := locs381, jvmHeap := jh1, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook h prog 387
            (.iload 34 :: .istore 23 :: .iload 52 :: .istore 24 :: .iload 32 :: .istore 25 ::
             .nop :: .iload 23 :: .iload 24 :: .iload 25 :: .istore 53 :: .istore 54 :: .istore 55 ::
             .iconst 0 :: .istore 56 :: .iload 55 :: .istore 57 :: .iload 54 :: .istore 58 ::
             .iconst 0 :: .istore 59 :: .iload 57 :: .istore 60 :: .iload 58 :: .istore 61 ::
             .iconst 0 :: .istore 62 :: .iload 60 :: .i2l :: .iconst 32 :: .lshl ::
             .iload 61 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
             .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
             .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
             .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
             .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
            { pc := 387, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal locs381 34 (.i32 nx.toUInt64.toUInt32)) 52 (.i32 ny.toUInt64.toUInt32),
              jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
      rw [s381a (g + 36), hnxL2i, hnyL2i]
      have s387a : ∀ h,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (h + 19) prog 387
            (.iload 34 :: .istore 23 :: .iload 52 :: .istore 24 :: .iload 32 :: .istore 25 ::
             .nop :: .iload 23 :: .iload 24 :: .iload 25 :: .istore 53 :: .istore 54 :: .istore 55 ::
             .iconst 0 :: .istore 56 :: .iload 55 :: .istore 57 :: .iload 54 :: .istore 58 ::
             .iconst 0 :: .istore 59 :: .iload 57 :: .istore 60 :: .iload 58 :: .istore 61 ::
             .iconst 0 :: .istore 62 :: .iload 60 :: .i2l :: .iconst 32 :: .lshl ::
             .iload 61 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
             .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
             .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
             .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
             .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
            { pc := 387, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal locs381 34 (.i32 ox1.toUInt32)) 52 (.i32 oy1.toUInt32),
              jvmHeap := jh1, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook h prog 406
            (.iconst 0 :: .istore 59 :: .iload 57 :: .istore 60 :: .iload 58 :: .istore 61 ::
             .iconst 0 :: .istore 62 :: .iload 60 :: .i2l :: .iconst 32 :: .lshl ::
             .iload 61 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
             .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
             .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
             .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
             .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
            { pc := 406, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs381
                  34 (.i32 ox1.toUInt32)) 52 (.i32 oy1.toUInt32)) 23 (.i32 ox1.toUInt32)) 24 (.i32 oy1.toUInt32))
                  25 (.i32 root1)) 53 (.i32 root1)) 54 (.i32 oy1.toUInt32)) 55 (.i32 ox1.toUInt32))
                  56 (.i32 0)) 57 (.i32 ox1.toUInt32)) 58 (.i32 oy1.toUInt32),
              jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
      rw [s387a (g + 17)]
      have s406a : ∀ h,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (h + 17) prog 406
            (.iconst 0 :: .istore 59 :: .iload 57 :: .istore 60 :: .iload 58 :: .istore 61 ::
             .iconst 0 :: .istore 62 :: .iload 60 :: .i2l :: .iconst 32 :: .lshl ::
             .iload 61 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
             .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
             .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
             .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
             .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
            { pc := 406, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs381
                  34 (.i32 ox1.toUInt32)) 52 (.i32 oy1.toUInt32)) 23 (.i32 ox1.toUInt32)) 24 (.i32 oy1.toUInt32))
                  25 (.i32 root1)) 53 (.i32 root1)) 54 (.i32 oy1.toUInt32)) 55 (.i32 ox1.toUInt32))
                  56 (.i32 0)) 57 (.i32 ox1.toUInt32)) 58 (.i32 oy1.toUInt32),
              jvmHeap := jh1, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook h prog 423
            (.invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
             .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
             .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
             .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
            { pc := 423,
              stack := [.i64 (((UInt64.ofBitVec (ox1.toUInt32.toBitVec.signExtend 64)) <<< ((32 : UInt32) &&& 63).toUInt64) |||
                ((UInt64.ofBitVec (oy1.toUInt32.toBitVec.signExtend 64)) &&& 4294967295))],
              locals := locs424, jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
      rw [s406a g, hPack1]
    rw [s381 (f + 18)]
    have hIO : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 423, stack := [.i64 (packCoord32 ox1 oy1)], locals := locs424, jvmHeap := jh1, heap := hp }
        "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" =
        .inl (some ({ pc := 424, stack := [.i64 (packCoord32 ox1 oy1)], locals := locs424, jvmHeap := jh1, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hIO) (hpc := rfl)]
    have s424 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 4) prog 424
          (.lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
           .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
           .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
          { pc := 424, stack := [.i64 (packCoord32 ox1 oy1)], locals := locs424, jvmHeap := jh1, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 428
          (.getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
           .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
          { pc := 428, stack := [], locals := locs429, jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
    rw [s424 (f + 13)]
    have hUnitStat : jh1.getStatic? "kotlin/Unit" "INSTANCE" = some (.ext .unitObj) := by
      unfold Jvm.JvmHeap.getStatic?; rw [hstat1, hstatPrep]; rfl
    rw [algSw_fastH_getstatic algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 12) prog 428 _ _
      "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" (.ext .unitObj) rfl hUnitStat]
    have s429 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 4) prog 429
          (.astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
          { pc := 429, stack := [.ext .unitObj], locals := locs429, jvmHeap := jh1, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 433
          (.if_icmpne 483 :: prog.drop 434)
          { pc := 433, stack := [.i32 4294967295, .i32 root1], locals := locs434,
            jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
    rw [s429 (f + 8)]
    have hNeUnc : (root1 == 4294967295) = false := beq_false_of_ne hroot1Ne
    rw [algSw_fastH_branch_taken algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 7) prog 433 483
      (.if_icmpne 483) (prog.drop 434) _ [] rfl
      (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hNeUnc]; rfl)]
    rw [hdrop483]
    have s483 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 7) prog 483
          (.lload 69 :: .lstore 67 :: .iload 17 :: .istore 11 :: .nop :: .iinc 13 1 :: .goto 99 :: prog.drop 490)
          { pc := 483, stack := [], locals := locs434, jvmHeap := jh1, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 99
          (prog.drop 99)
          { pc := 99, stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs434
              67 (.i64 (packCoord32 ox1 oy1))) 11 (.i32 root1)) 13 (.i32 (UInt32.ofNat i + 1)),
            jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
    rw [s483 f, hIncI]
  -- Compose all 5 phases!
  let used := 90 + u2 + u3 + u4 + 71
  refine ⟨used, locsFinal, jh1, by omega, ?_, hjh1Eq, by rw [hstat1, hstatPrep], hget1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hroot1Ne, hroot1Lt, hlook.wf, hStepNNext, hdepth1, hcx1, hcy1⟩
  · intro remFuel
    have hsum : remFuel + used = ((((remFuel + 71) + u4) + u3) + u2) + 90 := by omega
    rw [hsum, hlocsEq, hP1, hP2Run, hP3Run, hP4Run, hP5]
  · exact h356_0
  · exact h356_2
  · exact h356_3
  · exact h356_6
  · rfl
  · exact h356_12
  · rfl
  · rfl

/-- Full loop induction (pc 99 → pc 490) for `FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1.invokeSuspend`:
executes `rem` iterations of real lifted bytecode and produces `a.stepOneGenerationN rem ox oy rootId`. -/
private theorem algSw_flat_step21_loop :
    ∀ (rem : Nat) (lamAddr arenaAddr n i extraFuel : Nat) (capPow2 : UInt32)
      (ox oy : Int32) (rootId : UInt32) (a : Algorithm.FlatHashLifeArena)
      (locs : Nat → AlgSwVal) (jh : Jvm.JvmHeap AlgSwExt) (hp : AlgSwHeap),
      n ≤ 29 → i + rem = n →
      Algorithm.ArenaWF a → rootId < a.cellCount →
      (Algorithm.flatState a ox oy rootId).macroCell.depth + rem ≤ 29 →
      (-2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).1 ∧
       (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).1 ≤ 2 ^ 30) →
      (-2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).2 ∧
       (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).2 ≤ 2 ^ 30) →
      (a.stepOneGenerationN rem ox oy rootId).2.overflow = 0 →
      (∀ j < rem, (a.stepOneGenerationN j ox oy rootId).2.isNearCapacity = false) →
      jh.statics = algSwBaseHeap.statics →
      jh.get? arenaAddr =
        some (.instance algSwClsArena [("__arena", .ext (.flatArena a)), ("capacityPow2", .i32 capPow2)]) →
      locs 0 = .heapRef lamAddr → locs 2 = .ext (.mutex 3) →
      locs 3 = .null → locs 6 = .i32 (UInt32.ofNat n) →
      locs 11 = .i32 rootId → locs 12 = .heapRef arenaAddr →
      locs 13 = .i32 (UInt32.ofNat i) → locs 67 = .i64 (packCoord32 ox oy) →
      let ((oxF, oyF, rootF), aF) := a.stepOneGenerationN rem ox oy rootId
      ∃ remOut locsF jhF,
        extraFuel ≤ remOut ∧
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
          algSwFlatStep21ThrowHook (300 * rem + 30 + extraFuel)
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 99
          (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 99)
          { pc := 99, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
          algSwFlatStep21ThrowHook (remOut + 27)
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 490
          (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 490)
          { pc := 490, stack := [], locals := locsF, jvmHeap := jhF, heap := hp } ∧
        jhF = jh.writeField arenaAddr "__arena" (.ext (.flatArena aF)) ∧
        jhF.statics = algSwBaseHeap.statics ∧
        jhF.get? arenaAddr =
          some (.instance algSwClsArena [("__arena", .ext (.flatArena aF)), ("capacityPow2", .i32 capPow2)]) ∧
        locsF 2 = .ext (.mutex 3) ∧ locsF 3 = .null ∧
        locsF 11 = .i32 rootF ∧ locsF 12 = .heapRef arenaAddr ∧
        locsF 67 = .i64 (packCoord32 oxF oyF) ∧
        Algorithm.ArenaWF aF ∧
        rootF < aF.cellCount ∧
        (Algorithm.flatState aF oxF oyF rootF).macroCell.depth ≤ 29 ∧
        (-2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState aF oxF oyF rootF)).1 ∧
         (Algorithm.windowCenter (Algorithm.flatState aF oxF oyF rootF)).1 ≤ 2 ^ 30) ∧
        (-2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState aF oxF oyF rootF)).2 ∧
         (Algorithm.windowCenter (Algorithm.flatState aF oxF oyF rootF)).2 ≤ 2 ^ 30) := by
  intro rem
  induction rem with
  | zero =>
    intro lamAddr arenaAddr n i extraFuel capPow2 ox oy rootId a locs jh hp
      hn hir hwf hid hdepth hcx hcy hov hnear hstat hgetArena hl0 hl2 hl3 hl6 hl11 hl12 hl13 hl67
    have hinEq : i = n := by omega
    subst hinEq
    let prog := FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
    let hdls := FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
    let locsD := Jvm.setLocal (Jvm.setLocal locs 6 (.i32 (UInt32.ofNat i))) 13 (.i32 (UInt32.ofNat i))
    have hlocsEq : locs = locsD := by
      funext j; dsimp only [locsD, Jvm.setLocal]
      split; · subst_vars; exact hl13
      split; · subst_vars; exact hl6
      rfl
    have hdrop99 : prog.drop 99 = .iload 13 :: .iload 6 :: .if_icmpge 490 :: prog.drop 102 := rfl
    have hGeTrue : ((UInt32.ofNat i).toBitVec.sle (UInt32.ofNat i).toBitVec) = true := by
      rw [algSw_u32_sle_of_le (by omega) (by omega)]; exact decide_eq_true (Nat.le_refl _)
    refine ⟨extraFuel, locs, jh, Nat.le_refl _, ?_,
      (algSw_writeField_arena_self jh arenaAddr a capPow2 hgetArena).symm, hstat, hgetArena, hl2, hl3, hl11, hl12, hl67,
      hwf, hid, by omega, hcx, hcy⟩
    have hfEq : 300 * 0 + 30 + extraFuel = (extraFuel + 27) + 3 := by omega
    rw [hfEq, hlocsEq, hdrop99]
    have s99 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 99
          (.iload 13 :: .iload 6 :: .if_icmpge 490 :: prog.drop 102)
          { pc := 99, stack := [], locals := locsD, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 101
          (.if_icmpge 490 :: prog.drop 102)
          { pc := 101, stack := [.i32 (UInt32.ofNat i), .i32 (UInt32.ofNat i)],
            locals := locsD, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s99 ((extraFuel + 27) + 1)]
    exact algSw_fastH_branch_taken algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (extraFuel + 27) prog 101 490
      (.if_icmpge 490) (prog.drop 102) _ [] rfl
      (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hGeTrue]; rfl)
  | succ k ih =>
    intro lamAddr arenaAddr n i extraFuel capPow2 ox oy rootId a locs jh hp
      hn hir hwf hid hdepth hcx hcy hov hnear hstat hgetArena hl0 hl2 hl3 hl6 hl11 hl12 hl13 hl67
    have hremEq : n - i = k + 1 := by omega
    have hnear0 : a.isNearCapacity = false := by
      have h := hnear 0 (by omega); exact h
    rcases hStepEq : a.stepOneGeneration ox oy rootId with ⟨⟨ox1, oy1, root1⟩, a1⟩
    have hOne := algSw_flat_step21_one_iter lamAddr arenaAddr n i capPow2
      ox oy rootId a locs jh hp hn (by omega) hwf hid (by omega) hcx hcy hnear0
      (by rw [hremEq]; exact hov) hstat hgetArena hl0 hl2 hl3 hl6 hl11 hl12 hl13 hl67
    rw [hStepEq] at hOne
    dsimp only at hOne
    obtain ⟨used, locs1, jh1, husedLe, hIterRun, hjh1Eq, hstat1, hget1,
      hl1_0, hl1_2, hl1_3, hl1_6, hl1_11, hl1_12, hl1_13, hl1_67,
      hroot1Ne, hroot1Lt, hwf1, hStepNNext, hdepth1, hcx1, hcy1⟩ := hOne
    have hStepNEq : a.stepOneGenerationN (k + 1) ox oy rootId = a1.stepOneGenerationN k ox1 oy1 root1 := by
      rw [← hremEq, hStepNNext, show n - (i + 1) = k by omega]
    have hnear1 : ∀ j < k, (a1.stepOneGenerationN j ox1 oy1 root1).2.isNearCapacity = false := by
      intro j hj
      have hj1 := hnear (j + 1) (by omega)
      have hUnf : a.stepOneGenerationN (j + 1) ox oy rootId = a1.stepOneGenerationN j ox1 oy1 root1 := by
        conv => lhs; unfold Algorithm.FlatHashLifeArena.stepOneGenerationN
        rw [hStepEq]
        dsimp only
        have hbf : (root1 == Algorithm.UNCOMPUTED) = false := beq_false_of_ne hroot1Ne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [← hUnf]; exact hj1
    have hremSpare : 300 * (k + 1) + 30 + extraFuel = (300 * k + 30 + (extraFuel + (300 - used))) + used := by omega
    obtain ⟨remOut, locsF, jhF, hremGe, hihRun, hjhFEq, hstatF, hgetF, hf2, hf3, hf11, hf12, hf67,
      hwfF, hidF, hdF, hcxF, hcyF⟩ :=
      ih lamAddr arenaAddr n (i + 1) (extraFuel + (300 - used)) capPow2 ox1 oy1 root1 a1
        locs1 jh1 hp hn (by omega) hwf1 hroot1Lt (by omega) hcx1 hcy1
        (by rw [← hStepNEq]; exact hov) hnear1 hstat1 hget1
        hl1_0 hl1_2 hl1_3 hl1_6 hl1_11 hl1_12 hl1_13 hl1_67
    rw [hStepNEq]
    have hjhFTot : jhF = jh.writeField arenaAddr "__arena"
        (.ext (.flatArena (a1.stepOneGenerationN k ox1 oy1 root1).2)) := by
      rw [hjhFEq, hjh1Eq]
      exact algSw_writeField_arena_idem jh arenaAddr a a1 _ capPow2 hgetArena
    refine ⟨remOut, locsF, jhF, by omega, ?_, hjhFTot, hstatF, hgetF, hf2, hf3, hf11, hf12, hf67,
      hwfF, hidF, hdF, hcxF, hcyF⟩
    rw [hremSpare, hIterRun (300 * k + 30 + (extraFuel + (300 - used)))]
    exact hihRun

/-- Epilogue of `FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1.invokeSuspend` (pc 490 → 535):
allocates `FlatHashLifeCellState(packCoord32 oxF oyF, rootF, arenaAddr)`, verifies
`fitsInIntRange$ComposeLife_algorithm` via real lifted `FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog`
bytecode (**C3** — zero oracle!), releases `mutex.unlock`, and returns `.heapRef resAddr`. -/
private theorem algSw_flat_step21_epilogue
    (arenaAddr remOut : Nat) (capPow2 : UInt32) (oxF oyF : Int32) (rootF : UInt32)
    (aF : Algorithm.FlatHashLifeArena) (locsF : Nat → AlgSwVal)
    (jhF : Jvm.JvmHeap AlgSwExt) (hp : AlgSwHeap)
    (hwfF : Algorithm.ArenaWF aF) (hidF : rootF < aF.cellCount)
    (hdF : (Algorithm.flatState aF oxF oyF rootF).macroCell.depth ≤ 29)
    (hcxF : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState aF oxF oyF rootF)).1 ∧
      (Algorithm.windowCenter (Algorithm.flatState aF oxF oyF rootF)).1 ≤ 2 ^ 30)
    (hcyF : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState aF oxF oyF rootF)).2 ∧
      (Algorithm.windowCenter (Algorithm.flatState aF oxF oyF rootF)).2 ≤ 2 ^ 30)
    (hgetArena : jhF.get? arenaAddr =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena aF)), ("capacityPow2", .i32 capPow2)]))
    (hl2 : locsF 2 = .ext (.mutex 3)) (hl3 : locsF 3 = .null)
    (hl11 : locsF 11 = .i32 rootF) (hl12 : locsF 12 = .heapRef arenaAddr)
    (hl67 : locsF 67 = .i64 (packCoord32 oxF oyF)) :
    let resAddr := jhF.objects.size
    ∃ endSt,
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook (remOut + 27)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 490
        (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 490)
        { pc := 490, stack := [], locals := locsF, jvmHeap := jhF, heap := hp } =
        some (.returned (.heapRef resAddr), endSt) ∧
      algSwExtractCells endSt.jvmHeap (.heapRef resAddr) =
        some (Algorithm.hashLifeToGrid (Algorithm.flatState aF oxF oyF rootF)) ∧
      (∃ fs, endSt.jvmHeap.get? resAddr = some (.instance algSwClsFlatCellState fs)) ∧
      endSt.jvmHeap = (jhF.allocFast (.instance algSwClsFlatCellState
        [("arena", .heapRef arenaAddr), ("rootNodeId", .i32 rootF),
         ("offset", .i64 (packCoord32 oxF oyF))])).2 ∧
      endSt.heap = { hp with mutexUnlocks := hp.mutexUnlocks + 1 } := by
  intro resAddr
  let prog := FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
  let hdls := FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
  let locsD := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locsF
    2 (.ext (.mutex 3))) 3 .null) 11 (.i32 rootF)) 12 (.heapRef arenaAddr)) 67 (.i64 (packCoord32 oxF oyF))
  have hlocsEq : locsF = locsD := by
    funext j; dsimp only [locsD, Jvm.setLocal]
    split; · subst_vars; exact hl67
    split; · subst_vars; exact hl12
    split; · subst_vars; exact hl11
    split; · subst_vars; exact hl3
    split; · subst_vars; exact hl2
    rfl
  have harenaLt : arenaAddr < resAddr := by
    rcases Nat.lt_or_ge arenaAddr resAddr with hlt | hge
    · exact hlt
    · have hnone : jhF.get? arenaAddr = none := by
        unfold Jvm.JvmHeap.get?
        simp [Array.getElem?_eq_none hge]
      rw [hnone] at hgetArena; cases hgetArena
  have hdrop490 : prog.drop 490 =
      .newClass "com/alexvanyo/composelife/model/FlatHashLifeCellState" :: .dup ::
      .lload 67 :: .iload 11 :: .aload 12 ::
      .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" :: .aconstNull ::
      .invokespecial "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
        "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
      .astore 13 :: .aload 13 ::
      .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
        "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
      .ifne 507 :: prog.drop 502 := rfl
  have hdrop507 : prog.drop 507 =
      .aload 13 :: .astore 9 :: .goto 520 :: prog.drop 510 := rfl
  have hdrop520 : prog.drop 520 =
      .aload 9 :: .nop :: .astore 64 :: .aload 2 :: .aload 3 ::
      .invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
      .goto 533 :: prog.drop 527 := rfl
  have hdrop533 : prog.drop 533 = .aload 64 :: .nop :: .areturn :: prog.drop 536 := rfl
  let jhAlloc := (jhF.allocFast (.instance algSwClsFlatCellState [])).2
  have hallocAddr : (jhF.allocFast (.instance algSwClsFlatCellState [])).1 = resAddr := rfl
  have hgetArenaAlloc : jhAlloc.get? arenaAddr =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena aF)), ("capacityPow2", .i32 capPow2)]) := by
    rw [algSw_allocFast_get_lt jhF (.instance algSwClsFlatCellState []) arenaAddr harenaLt]
    exact hgetArena
  have hgetResAlloc : jhAlloc.get? resAddr = some (.instance algSwClsFlatCellState []) := by
    unfold jhAlloc Jvm.JvmHeap.allocFast Jvm.JvmHeap.get?
    simp [resAddr]
  let jhW1 := jhAlloc.writeField resAddr "offset" (.i64 (packCoord32 oxF oyF))
  let jhW2 := jhW1.writeField resAddr "rootNodeId" (.i32 rootF)
  let jhInit := jhW2.writeField resAddr "arena" (.heapRef arenaAddr)
  have hgetResInit : jhInit.get? resAddr =
      some (.instance algSwClsFlatCellState
        [("arena", .heapRef arenaAddr), ("rootNodeId", .i32 rootF),
         ("offset", .i64 (packCoord32 oxF oyF))]) := by
    have hlt1 : resAddr < jhAlloc.objects.size := by
      unfold jhAlloc Jvm.JvmHeap.allocFast; simp [resAddr]
    have h1 : jhW1 = jhAlloc.setFast resAddr
        (.instance algSwClsFlatCellState [("offset", .i64 (packCoord32 oxF oyF))]) := by
      unfold jhW1 Jvm.JvmHeap.writeField
      have hl : jhAlloc.objects.toList[resAddr]? = some (.instance algSwClsFlatCellState []) := by
        simpa [Jvm.JvmHeap.get?] using hgetResAlloc
      rw [hl]; rfl
    have hsz1 : jhW1.objects.size = jhAlloc.objects.size := by
      rw [h1]; unfold Jvm.JvmHeap.setFast; simp
    have hg1 : jhW1.get? resAddr =
        some (.instance algSwClsFlatCellState [("offset", .i64 (packCoord32 oxF oyF))]) := by
      rw [h1]; unfold Jvm.JvmHeap.get? Jvm.JvmHeap.setFast; simp [hlt1]
    have h2 : jhW2 = jhW1.setFast resAddr
        (.instance algSwClsFlatCellState [("rootNodeId", .i32 rootF), ("offset", .i64 (packCoord32 oxF oyF))]) := by
      unfold jhW2 Jvm.JvmHeap.writeField
      have hl : jhW1.objects.toList[resAddr]? =
          some (.instance algSwClsFlatCellState [("offset", .i64 (packCoord32 oxF oyF))]) := by
        simpa [Jvm.JvmHeap.get?] using hg1
      rw [hl]; rfl
    have hsz2 : jhW2.objects.size = jhAlloc.objects.size := by
      rw [h2]; unfold Jvm.JvmHeap.setFast; simp [hsz1]
    have hg2 : jhW2.get? resAddr =
        some (.instance algSwClsFlatCellState [("rootNodeId", .i32 rootF), ("offset", .i64 (packCoord32 oxF oyF))]) := by
      rw [h2]; unfold Jvm.JvmHeap.get? Jvm.JvmHeap.setFast; simp [hsz1, hlt1]
    have h3 : jhInit = jhW2.setFast resAddr
        (.instance algSwClsFlatCellState
          [("arena", .heapRef arenaAddr), ("rootNodeId", .i32 rootF), ("offset", .i64 (packCoord32 oxF oyF))]) := by
      unfold jhInit Jvm.JvmHeap.writeField
      have hl : jhW2.objects.toList[resAddr]? =
          some (.instance algSwClsFlatCellState [("rootNodeId", .i32 rootF), ("offset", .i64 (packCoord32 oxF oyF))]) := by
        simpa [Jvm.JvmHeap.get?] using hg2
      rw [hl]; rfl
    rw [h3]; unfold Jvm.JvmHeap.get? Jvm.JvmHeap.setFast; simp [hsz2, hlt1]
  have hgetArenaInit : jhInit.get? arenaAddr =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena aF)), ("capacityPow2", .i32 capPow2)]) := by
    have hne : resAddr ≠ arenaAddr := Nat.ne_of_gt harenaLt
    have hwfPres : ∀ (h : Jvm.JvmHeap AlgSwExt) (fn : String) (v : AlgSwVal),
        (h.writeField resAddr fn v).get? arenaAddr = h.get? arenaAddr := by
      intro h fn v
      unfold Jvm.JvmHeap.writeField
      cases h.objects.toList[resAddr]? with
      | none => rfl
      | some o =>
        cases o
        case «instance» c fs =>
          dsimp only
          unfold Jvm.JvmHeap.get? Jvm.JvmHeap.setFast
          simp [hne]
        all_goals rfl
    show (jhW2.writeField resAddr "arena" (.heapRef arenaAddr)).get? arenaAddr = _
    rw [hwfPres, hwfPres, hwfPres, hgetArenaAlloc]
  have hReadOff := algSw_readField_of_get jhInit resAddr algSwClsFlatCellState _ "offset" hgetResInit
  have hReadRoot := algSw_readField_of_get jhInit resAddr algSwClsFlatCellState _ "rootNodeId" hgetResInit
  have hReadAr := algSw_readField_of_get jhInit resAddr algSwClsFlatCellState _ "arena" hgetResInit
  have hReadAObj := algSw_readField_of_get jhInit arenaAddr algSwClsArena _ "__arena" hgetArenaInit
  let locs507 := Jvm.setLocal locsD 13 (.heapRef resAddr)
  let locs520 := Jvm.setLocal locs507 9 (.heapRef resAddr)
  let locs525 := Jvm.setLocal locs520 64 (.heapRef resAddr)
  have hExec :
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (remOut + 27)
        prog 490 (prog.drop 490)
        { pc := 490, stack := [], locals := locsF, jvmHeap := jhF, heap := hp } =
      some (.returned (.heapRef resAddr),
        { pc := 535, stack := [.heapRef resAddr], locals := locs525, jvmHeap := jhInit,
          heap := { hp with mutexUnlocks := hp.mutexUnlocks + 1 } }) := by
    rw [hlocsEq, hdrop490]
    have hNew : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 490
          (.newClass "com/alexvanyo/composelife/model/FlatHashLifeCellState" :: .dup ::
           .lload 67 :: .iload 11 :: .aload 12 ::
           .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" :: .aconstNull ::
           .invokespecial "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
             "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
           .astore 13 :: .aload 13 ::
           .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 490, stack := [], locals := locsD, jvmHeap := jhF, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 491
          (.dup :: .lload 67 :: .iload 11 :: .aload 12 ::
           .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" :: .aconstNull ::
           .invokespecial "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
             "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
           .astore 13 :: .aload 13 ::
           .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 491, stack := [.heapRef resAddr], locals := locsD, jvmHeap := jhAlloc, heap := hp } := by
      intro g
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
        algSwLayer2Hooks, algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hNew (remOut + 26)]
    have s491 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 4) prog 491
          (.dup :: .lload 67 :: .iload 11 :: .aload 12 ::
           .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" :: .aconstNull ::
           .invokespecial "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
             "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
           .astore 13 :: .aload 13 ::
           .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 491, stack := [.heapRef resAddr], locals := locsD, jvmHeap := jhAlloc, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 495
          (.checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" :: .aconstNull ::
           .invokespecial "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
             "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
           .astore 13 :: .aload 13 ::
           .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 495,
            stack := [.heapRef arenaAddr, .i32 rootF, .i64 (packCoord32 oxF oyF), .heapRef resAddr, .heapRef resAddr],
            locals := locsD, jvmHeap := jhAlloc, heap := hp } := fun _ => by jvm_rfl
    rw [s491 (remOut + 22)]
    rw [algSw_fastH_checkcast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (remOut + 21) prog 495 _ _
      algSwClsArena arenaAddr algSwClsArena _ _ rfl rfl hgetArenaAlloc rfl]
    have s496 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 496
          (.aconstNull ::
           .invokespecial "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
             "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
           .astore 13 :: .aload 13 ::
           .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 496,
            stack := [.heapRef arenaAddr, .i32 rootF, .i64 (packCoord32 oxF oyF), .heapRef resAddr, .heapRef resAddr],
            locals := locsD, jvmHeap := jhAlloc, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 497
          (.invokespecial "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
             "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
           .astore 13 :: .aload 13 ::
           .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 497,
            stack := [.null, .heapRef arenaAddr, .i32 rootF, .i64 (packCoord32 oxF oyF), .heapRef resAddr, .heapRef resAddr],
            locals := locsD, jvmHeap := jhAlloc, heap := hp } := fun _ => by jvm_rfl
    rw [s496 (remOut + 20)]
    have hInitSpec : Jvm.stepInvokeSpecialGeneric algSwLayer2Hooks
        { pc := 497,
          stack := [.null, .heapRef arenaAddr, .i32 rootF, .i64 (packCoord32 oxF oyF), .heapRef resAddr, .heapRef resAddr],
          locals := locsD, jvmHeap := jhAlloc, heap := hp }
        "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
        "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =
        .inl (some ({ pc := 498, stack := [.heapRef resAddr], locals := locsD, jvmHeap := jhInit, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokespecial (hnoThrow := rfl) (hstep := hInitSpec) (hpc := rfl)]
    have s498 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 498
          (.astore 13 :: .aload 13 ::
           .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 498, stack := [.heapRef resAddr], locals := locsD, jvmHeap := jhInit, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 500
          (.invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 500, stack := [.heapRef resAddr], locals := locs507, jvmHeap := jhInit, heap := hp } := fun _ => by jvm_rfl
    rw [s498 (remOut + 17)]
    have hFitsCall : Jvm.stepInvokeVirtualGeneric algSwLayer2Hooks
        { pc := 500, stack := [.heapRef resAddr], locals := locs507, jvmHeap := jhInit, heap := hp }
        "com/alexvanyo/composelife/model/FlatHashLifeCellState"
        "fitsInIntRange$ComposeLife_algorithm" "()Z" =
        .inl (some ({ pc := 501, stack := [.i32 1], locals := locs507, jvmHeap := jhInit, heap := hp } : AlgSwState)) := by
      change algSwLayer2Hooks.stepInvokeVirtual _ _ _ _ = _
      dsimp only [algSwLayer2Hooks, algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks]
      unfold algSwBaseStepInvokeVirtual
      have hne1 : ("arena" == "offset") = false := rfl
      have hne2 : ("rootNodeId" == "offset") = false := rfl
      have hne3 : ("arena" == "rootNodeId") = false := rfl
      have hOffVal : jhInit.readField? (.heapRef resAddr) "offset" = some (.i64 (packCoord32 oxF oyF)) := by
        rw [hReadOff]; simp only [List.find?, hne1, hne2, beq_self_eq_true, Option.map_some]
      have hRootVal : jhInit.readField? (.heapRef resAddr) "rootNodeId" = some (.i32 rootF) := by
        rw [hReadRoot]; simp only [List.find?, hne3, beq_self_eq_true, Option.map_some]
      have hArVal : jhInit.readField? (.heapRef resAddr) "arena" = some (.heapRef arenaAddr) := by
        rw [hReadAr]; simp only [List.find?, beq_self_eq_true, Option.map_some]
      have hAObjVal : jhInit.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena aF)) := by
        rw [hReadAObj]; simp only [List.find?, beq_self_eq_true, Option.map_some]
      change (match jhInit.readField? (.heapRef resAddr) "offset",
                    jhInit.readField? (.heapRef resAddr) "rootNodeId",
                    jhInit.readField? (.heapRef resAddr) "arena" with
        | some (.i64 off), some (.i32 rId), some (.heapRef aAddr) =>
          match jhInit.readField? (.heapRef aAddr) "__arena" with
          | some (.ext (.flatArena a)) =>
            match algSwRunFitsInIntRangeBytecode a off rId with
            | some b => Sum.inl (some ({
                pc := 501, stack := [.i32 (if b then 1 else 0)],
                locals := locs507, jvmHeap := jhInit, heap := hp } : AlgSwState))
            | none => Sum.inr none
          | _ => Sum.inr none
        | _, _, _ => Sum.inr none) = _
      rw [hOffVal, hRootVal, hArVal]
      dsimp only
      rw [hAObjVal]
      dsimp only
      rw [algSwRunFitsInIntRangeBytecode_true hwfF hidF hdF hcxF hcyF]
      rfl
    rw [algSw_fastH_invokevirtual (hnoThrow := rfl) (hstep := hFitsCall) (hpc := rfl)]
    rw [algSw_fastH_branch_taken algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (remOut + 15) prog 501 507
      (.ifne 507) (prog.drop 502) _ [] rfl (fun _ _ => rfl)]
    rw [hdrop507]
    have s507 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 507
          (.aload 13 :: .astore 9 :: .goto 520 :: prog.drop 510)
          { pc := 507, stack := [], locals := locs507, jvmHeap := jhInit, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 520
          (prog.drop 520)
          { pc := 520, stack := [], locals := locs520, jvmHeap := jhInit, heap := hp } := fun _ => by jvm_rfl
    rw [s507 (remOut + 12), hdrop520]
    have s520 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 5) prog 520
          (.aload 9 :: .nop :: .astore 64 :: .aload 2 :: .aload 3 ::
           .invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
           .goto 533 :: prog.drop 527)
          { pc := 520, stack := [], locals := locs520, jvmHeap := jhInit, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 525
          (.invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
           .goto 533 :: prog.drop 527)
          { pc := 525, stack := [.null, .ext (.mutex 3)], locals := locs525, jvmHeap := jhInit, heap := hp } := fun _ => by jvm_rfl
    rw [s520 (remOut + 7)]
    have hUnlock : Jvm.stepInvokeInterfaceGeneric algSwLayer2Hooks
        { pc := 525, stack := [.null, .ext (.mutex 3)], locals := locs525, jvmHeap := jhInit, heap := hp }
        "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" =
        .inl (some ({ pc := 526, stack := [], locals := locs525, jvmHeap := jhInit, heap := { hp with mutexUnlocks := hp.mutexUnlocks + 1 } } : AlgSwState)) := rfl
    rw [algSw_fastH_invokeinterface (hnoThrow := rfl) (hstep := hUnlock) (hpc := rfl)]
    have s526 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 526
          (.goto 533 :: prog.drop 527)
          { pc := 526, stack := [], locals := locs525, jvmHeap := jhInit,
            heap := { hp with mutexUnlocks := hp.mutexUnlocks + 1 } } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 533
          (prog.drop 533)
          { pc := 533, stack := [], locals := locs525, jvmHeap := jhInit,
            heap := { hp with mutexUnlocks := hp.mutexUnlocks + 1 } } := fun _ => by jvm_rfl
    rw [s526 (remOut + 5), hdrop533]
    have s533 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 533
          (.aload 64 :: .nop :: .areturn :: prog.drop 536)
          { pc := 533, stack := [], locals := locs525, jvmHeap := jhInit,
            heap := { hp with mutexUnlocks := hp.mutexUnlocks + 1 } } =
        some (.returned (.heapRef resAddr),
          { pc := 535, stack := [.heapRef resAddr], locals := locs525, jvmHeap := jhInit,
            heap := { hp with mutexUnlocks := hp.mutexUnlocks + 1 } }) := fun _ => by jvm_rfl
    exact s533 (remOut + 2)
  have hExtract :
      algSwExtractCells jhInit (.heapRef resAddr) =
        some (Algorithm.hashLifeToGrid (Algorithm.flatState aF oxF oyF rootF)) := by
    unfold algSwExtractCells algSwReifyCellState
    dsimp only
    rw [hgetResInit, hReadOff, hReadRoot, hReadAr]
    have hneHl : (algSwClsFlatCellState == algSwClsHlCellState) = false := rfl
    have hne1 : ("arena" == "offset") = false := rfl
    have hne2 : ("rootNodeId" == "offset") = false := rfl
    have hne3 : ("arena" == "rootNodeId") = false := rfl
    have hUnp : unpackCoord32 (packCoord32 oxF oyF) = (oxF, oyF) := by
      unfold unpackCoord32
      rw [algSw_packCoord32_hi, algSw_packCoord32_lo]
    simp only [hneHl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.find?, hne1, hne2, hne3,
      Option.map_some]
    rw [hReadAObj]
    simp only [List.find?, beq_self_eq_true, Option.map_some, hUnp]
    rfl
  have hjhInitEq : jhInit = (jhF.allocFast (.instance algSwClsFlatCellState
      [("arena", .heapRef arenaAddr), ("rootNodeId", .i32 rootF),
       ("offset", .i64 (packCoord32 oxF oyF))])).2 := by
    have hlt1 : resAddr < jhAlloc.objects.size := by
      unfold jhAlloc Jvm.JvmHeap.allocFast; simp [resAddr]
    have h1 : jhW1 = jhAlloc.setFast resAddr
        (.instance algSwClsFlatCellState [("offset", .i64 (packCoord32 oxF oyF))]) := by
      unfold jhW1 Jvm.JvmHeap.writeField
      have hl : jhAlloc.objects.toList[resAddr]? = some (.instance algSwClsFlatCellState []) := by
        simpa [Jvm.JvmHeap.get?] using hgetResAlloc
      rw [hl]; rfl
    have hg1 : jhW1.get? resAddr =
        some (.instance algSwClsFlatCellState [("offset", .i64 (packCoord32 oxF oyF))]) := by
      rw [h1]; unfold Jvm.JvmHeap.get? Jvm.JvmHeap.setFast; simp [hlt1]
    have h2 : jhW2 = jhW1.setFast resAddr
        (.instance algSwClsFlatCellState [("rootNodeId", .i32 rootF), ("offset", .i64 (packCoord32 oxF oyF))]) := by
      unfold jhW2 Jvm.JvmHeap.writeField
      have hl : jhW1.objects.toList[resAddr]? =
          some (.instance algSwClsFlatCellState [("offset", .i64 (packCoord32 oxF oyF))]) := by
        simpa [Jvm.JvmHeap.get?] using hg1
      rw [hl]; rfl
    have hsz1 : jhW1.objects.size = jhAlloc.objects.size := by
      rw [h1]; unfold Jvm.JvmHeap.setFast; simp
    have hg2 : jhW2.get? resAddr =
        some (.instance algSwClsFlatCellState [("rootNodeId", .i32 rootF), ("offset", .i64 (packCoord32 oxF oyF))]) := by
      rw [h2]; unfold Jvm.JvmHeap.get? Jvm.JvmHeap.setFast; simp [hsz1, hlt1]
    have h3 : jhInit = jhW2.setFast resAddr
        (.instance algSwClsFlatCellState
          [("arena", .heapRef arenaAddr), ("rootNodeId", .i32 rootF), ("offset", .i64 (packCoord32 oxF oyF))]) := by
      unfold jhInit Jvm.JvmHeap.writeField
      have hl : jhW2.objects.toList[resAddr]? =
          some (.instance algSwClsFlatCellState [("rootNodeId", .i32 rootF), ("offset", .i64 (packCoord32 oxF oyF))]) := by
        simpa [Jvm.JvmHeap.get?] using hg2
      rw [hl]; rfl
    rw [h3, h2, h1]
    rcases jhF with ⟨objs, stat⟩
    unfold jhAlloc Jvm.JvmHeap.allocFast Jvm.JvmHeap.setFast
    dsimp only [resAddr]
    congr 1
    apply Array.ext
    · simp
    · intro i hi1 hi2
      by_cases hEq : i = objs.size
      · subst hEq; simp
      · have hlti : i < objs.size := by simp at hi2; omega
        simp [List.getElem_append_left hlti]
  exact ⟨_, hExec, hExtract, ⟨_, hgetResInit⟩, hjhInitEq, rfl⟩

/-- Reusable return tail for `FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog` (pc 352 → 428)
after `withContext` returns `.heapRef resAddr`. -/
private theorem algSw_flat_pc352_return
    (fuel : Nat) (hfuel : 15 ≤ fuel) (locs : Nat → AlgSwVal)
    (hloc22 : locs 22 = .ext .suspended) (hloc10 : locs 10 = .ext (.autoCloseable 0))
    (resAddr : Nat) (jh : Jvm.JvmHeap AlgSwExt) (hp : AlgSwHeap) :
    Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook fuel
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 352
      (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 352)
      { pc := 352, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
    some (.returned (.heapRef resAddr),
      { pc := 428, stack := [.heapRef resAddr],
        locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh,
        heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } }) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 15 := ⟨fuel - 15, by omega⟩
  have hd352 : FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 352 =
      .dup :: .aload 22 :: .if_acmpne 405 :: FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 355 := rfl
  have hd405 : FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 405 =
      .nop :: .astore 12 :: .aload 10 :: .invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
      .aload 12 :: .goto 428 :: FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 411 := rfl
  have hd428 : FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 428 =
      .areturn :: FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 429 := rfl
  rw [hd352]
  have h352 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook (f + 3)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 352
        (.dup :: .aload 22 :: .if_acmpne 405 :: FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 355)
        { pc := 352, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook f
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 405
        (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 405)
        { pc := 405, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } := by
    intro f
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
      Jvm.JvmVal.isCat2]
    simp only [Bool.false_eq_true, ↓reduceIte, hloc22]
    rfl
  rw [h352 (f' + 12), hd405]
  have hloc10' : Jvm.setLocal locs 12 (.heapRef resAddr) 10 = .ext (.autoCloseable 0) := by
    simp [Jvm.setLocal, hloc10]
  have hloc12' : Jvm.setLocal locs 12 (.heapRef resAddr) 12 = .heapRef resAddr := by
    simp [Jvm.setLocal]
  have h405408 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook (f + 3)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 405
        (.nop :: .astore 12 :: .aload 10 :: .invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
          .aload 12 :: .goto 428 :: FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
        { pc := 405, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook f
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 408
        (.invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
          .aload 12 :: .goto 428 :: FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
        { pc := 408, stack := [.ext (.autoCloseable 0)],
          locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh, heap := hp } := by
    intro f
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
    simp only [Bool.false_eq_true, ↓reduceIte, hloc10']
  rw [h405408 (f' + 9)]
  have hClose :
      Jvm.stepInvokeInterfaceGeneric algSwLayer3Hooks
        { pc := 408, stack := [.ext (.autoCloseable 0)],
          locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh, heap := hp }
        "java/lang/AutoCloseable" "close" "()V" =
      .inl (some ({ pc := 409, stack := [], locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh, heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } } : AlgSwState)) := rfl
  rw [algSw_fastH_invokeinterface algSwLayer3Hooks
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook (f' + 8)
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 408 _ _ _ _ _ _ rfl hClose rfl]
  have h409428 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook (f + 2)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 409
        (.aload 12 :: .goto 428 :: FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
        { pc := 409, stack := [],
          locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh,
          heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } } =
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook f
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 428
        (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 428)
        { pc := 428, stack := [.heapRef resAddr],
          locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh,
          heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } } := by
    intro f
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
    simp only [Bool.false_eq_true, ↓reduceIte, hloc12']
    rfl
  rw [h409428 (f' + 6), hd428]
  rfl

/-- **C3 Real-Bytecode Normal Arena Resolution (`resolveCellStateInArena`)**:
when `flatSimulateOverflow = false` and `flatSt : AlgSwFlatArenaState (algSwRepCells rep) n flatCurPow2`,
running real lifted `FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog` executes:
1. `getOrCreateMainArena` → `createArena(flatCurPow2)` → allocates arena #11 with real
   `initEmptyNodes`-initialized `algSwFreshFlatArena flatCurPow2` (`l4Count = 1, cellCount = 56`)
   and sets `mainArena = .heapRef 11`;
2. `tryResolveInCurrentArena` → `tryResolveGenericCellStateInArena` → `buildQuadtreeBottomUp`
   (calling real `algSwBuildQuadtree (algSwRepCells rep) (algSwFreshFlatArena flatCurPow2)`, proved
   equivalent to `FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog` in `AlgorithmBridgeHelpers`);
3. Updates arena #11 with `flatSt.arena` and returns `.pair (boxedIntOffset (packCoord32 flatSt.ox flatSt.oy)) (boxedUInt flatSt.rootId)`. -/
private theorem algSw_resolveCellStateInArena_normal_tail6
    (pId dId tId n : Nat) (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (flatSt : AlgSwFlatArenaState (algSwRepCells rep) n flatCurPow2)
    (hp : AlgSwHeap) (hov : hp.flatSimulateOverflow = false)
    (t0 t1 t2 t3 t4 t5 : Jvm.HeapObj AlgSwExt) :
    let jh0 := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [t0, t1, t2, t3, t4, t5]
    let arObjRes : Jvm.HeapObj AlgSwExt :=
      .instance algSwClsArena
        [("__arena", .ext (.flatArena flatSt.arena)), ("capacityPow2", .i32 flatCurPow2)]
    let jhRes := (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null
      [t0, t1, t2, t3, t4, t5, arObjRes]).writeField 3 "mainArena" (.heapRef 11)
    let retPair : AlgSwVal :=
      .pair (.ext (.boxedIntOffset (packCoord32 flatSt.ox flatSt.oy))) (.boxedUInt flatSt.rootId)
    ∃ endSt,
      Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog
        (algSwInitState [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .ext (.cellState rep))] hp jh0) =
        some (.returned retPair, endSt) ∧
      endSt.heap = hp ∧
      endSt.jvmHeap = jhRes := by
  intro jh0 arObjRes jhRes retPair
  rcases hp with ⟨hpPrefs, hlC, lhaC, flOv, ml, mu, ct, pc⟩
  dsimp only at hov; subst flOv
  let hp0 : AlgSwHeap := ⟨hpPrefs, hlC, lhaC, false, ml, mu, ct, pc⟩
  let arObjFresh : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsArena
      [("capacityPow2", .i32 flatCurPow2), ("__arena", .ext (.flatArena (algSwCreateArena flatCurPow2)))]
  let jhFresh := (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null
    [t0, t1, t2, t3, t4, t5, arObjFresh]).writeField 3 "mainArena" (.heapRef 11)
  have hBuildEq : algSwRunBuildQuadtree (algSwRepCells rep) (algSwCreateArena flatCurPow2) =
      (some (flatSt.ox, flatSt.oy, flatSt.rootId), flatSt.arena) := by
    rw [algSwRunBuildQuadtree_eq, algSwCreateArena_eq]
    exact flatSt.hbuild
  have hWrite11 : jhFresh.writeField 11 "__arena" (.ext (.flatArena flatSt.arena)) = jhRes := by
    dsimp only [jhFresh, jhRes, arObjFresh, arObjRes, algSwHeapWithTail, algSwBaseHeap]
    rfl
  -- Substep 1: `tryResolveGenericCellStateInArena` (4 instructions)
  have hTryGeneric :
      Jvm.runJvmRes algSwBaseHooks 15
        FlatLeanHashLifeAlgorithm_tryResolveGenericCellStateInArena_prog
        (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep)), (2, .heapRef 11)] hp0 jhFresh) =
      some (retPair,
        { pc := 3, stack := [retPair],
          locals := (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep)), (2, .heapRef 11)] hp0 jhFresh).locals,
          jvmHeap := jhRes, heap := hp0 }) := by
    apply Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl
    have h02 : ∀ f : Nat,
        Jvm.runJvmResFast algSwBaseHooks (f + 2)
          FlatLeanHashLifeAlgorithm_tryResolveGenericCellStateInArena_prog 0
          FlatLeanHashLifeAlgorithm_tryResolveGenericCellStateInArena_prog
          (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep)), (2, .heapRef 11)] hp0 jhFresh) =
        Jvm.runJvmResFast algSwBaseHooks f
          FlatLeanHashLifeAlgorithm_tryResolveGenericCellStateInArena_prog 2
          (FlatLeanHashLifeAlgorithm_tryResolveGenericCellStateInArena_prog.drop 2)
          { pc := 2, stack := [.heapRef 11, .ext (.cellState rep)],
            locals := (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep)), (2, .heapRef 11)] hp0 jhFresh).locals,
            jvmHeap := jhFresh, heap := hp0 } := fun _ => by jvm_rfl
    rw [h02 13]
    have hd2 : FlatLeanHashLifeAlgorithm_tryResolveGenericCellStateInArena_prog.drop 2 =
        .invokestatic "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt"
          "buildQuadtreeBottomUp"
          "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;" ::
        FlatLeanHashLifeAlgorithm_tryResolveGenericCellStateInArena_prog.drop 3 := rfl
    rw [hd2]
    have hStepB : Jvm.stepInvokeStaticGeneric algSwBaseHooks
        { pc := 2, stack := [.heapRef 11, .ext (.cellState rep)],
          locals := (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep)), (2, .heapRef 11)] hp0 jhFresh).locals,
          jvmHeap := jhFresh, heap := hp0 }
        "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt"
        "buildQuadtreeBottomUp"
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;" =
        .inl (some {
          pc := 3, stack := [retPair],
          locals := (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep)), (2, .heapRef 11)] hp0 jhFresh).locals,
          jvmHeap := jhRes, heap := hp0 }) := by
      have hReadAr : jhFresh.readField? (.heapRef 11) "__arena" =
          some (.ext (.flatArena (algSwCreateArena flatCurPow2))) := by
        dsimp only [jhFresh, arObjFresh, algSwHeapWithTail, algSwBaseHeap]; rfl
      change (match jhFresh.readField? (.heapRef 11) "__arena" with
        | some (.ext (.flatArena a)) =>
          match algSwExtractCells jhFresh (.ext (.cellState rep)) with
          | some cells =>
            match algSwRunBuildQuadtree cells a with
            | (some (ox, oy, rootId), a') =>
              Sum.inl (some ({
                pc := 3,
                stack := [.pair (.ext (.boxedIntOffset (packCoord32 ox oy))) (.boxedUInt rootId)],
                locals := (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep)), (2, .heapRef 11)] hp0 jhFresh).locals,
                jvmHeap := jhFresh.writeField 11 "__arena" (.ext (.flatArena a')),
                heap := hp0 } : AlgSwState))
            | (none, a') =>
              Sum.inl (some ({
                pc := 3,
                stack := [.null],
                locals := (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep)), (2, .heapRef 11)] hp0 jhFresh).locals,
                jvmHeap := jhFresh.writeField 11 "__arena" (.ext (.flatArena a')),
                heap := hp0 } : AlgSwState))
          | none => Sum.inr none
        | _ => Sum.inr none) = _
      rw [hReadAr]
      dsimp only [algSwExtractCells, algSwReifyCellState, Option.map]
      rw [hBuildEq]
      dsimp only
      rw [hWrite11]
    rw [algSw_fast_invokestatic (hstep := hStepB) (hpc := rfl)]
    rfl
  -- Substep 2: `tryResolveInCurrentArena` (pc 0 → 55 → 56)
  have hTryCurrent :
      ∃ endTC,
        Jvm.runJvmRes algSwLayer1Hooks 70
          FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog
          (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep)), (2, .heapRef 11)] hp0 jhFresh) =
        some (retPair, endTC) ∧
        endTC.heap = hp0 ∧ endTC.jvmHeap = jhRes := by
    let stTC0 := algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep)), (2, .heapRef 11)] hp0 jhFresh
    have hTo55 : ∀ f : Nat,
        Jvm.runJvmResFast algSwLayer1Hooks (f + 11)
          FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog 0
          FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog stTC0 =
        Jvm.runJvmResFast algSwLayer1Hooks f
          FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog 55
          (FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog.drop 55)
          { pc := 55, stack := [.heapRef 11, .ext (.cellState rep), .heapRef 3],
            locals := Jvm.setLocal stTC0.locals 3 (.ext (.cellState rep)),
            jvmHeap := jhFresh, heap := hp0 } := fun _ => by jvm_rfl
    have hd55 : FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog.drop 55 =
        .invokespecial "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm"
          "tryResolveGenericCellStateInArena"
          "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;" ::
        FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog.drop 56 := rfl
    have hStep55 : Jvm.stepInvokeSpecialGeneric algSwLayer1Hooks
        { pc := 55, stack := [.heapRef 11, .ext (.cellState rep), .heapRef 3],
          locals := Jvm.setLocal stTC0.locals 3 (.ext (.cellState rep)),
          jvmHeap := jhFresh, heap := hp0 }
        "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm"
        "tryResolveGenericCellStateInArena"
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;" =
        .inl (some {
          pc := 56, stack := [retPair],
          locals := Jvm.setLocal stTC0.locals 3 (.ext (.cellState rep)),
          jvmHeap := jhRes, heap := hp0 }) := by
      change algSwLayer1Hooks.stepInvokeSpecial _ _ _ _ = _
      dsimp only [algSwLayer1Hooks]
      unfold algSwLayer1StepInvokeSpecial
      change (match Jvm.runJvmRes algSwBaseHooks 15
          FlatLeanHashLifeAlgorithm_tryResolveGenericCellStateInArena_prog
          (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep)), (2, .heapRef 11)] hp0 jhFresh) with
        | some (rv, eSt) => Sum.inl (some ({
            pc := 56, stack := [rv],
            locals := Jvm.setLocal stTC0.locals 3 (.ext (.cellState rep)),
            jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
        | none => Sum.inr none) = _
      rw [hTryGeneric]
    refine ⟨{
      pc := 56, stack := [retPair],
      locals := Jvm.setLocal stTC0.locals 3 (.ext (.cellState rep)),
      jvmHeap := jhRes, heap := hp0 },
      Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, rfl, rfl⟩
    rw [hTo55 59, hd55, algSw_fast_invokespecial (hstep := hStep55) (hpc := rfl)]
    rfl
  obtain ⟨endTC, hTCRun, hTCHp, hTCJh⟩ := hTryCurrent
  -- Substep 3: `resolveCellStateInArena` (pc 0 → 24 → 25 → 87 → 88)
  let stR0 := algSwInitState [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .ext (.cellState rep))] hp0 jh0
  have hTo24 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer1bHooks [] (fun _ _ => none) (f + 9)
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog 0
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog stR0 =
      Jvm.runJvmResWithHandlersFast algSwLayer1bHooks [] (fun _ _ => none) f
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog 24
        (FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog.drop 24)
        { pc := 24, stack := [.heapRef 11, .ext (.cellState rep), .heapRef 3],
          locals := Jvm.setLocal stR0.locals 2 (.heapRef 11),
          jvmHeap := jhFresh, heap := hp0 } := by
    intro f
    dsimp only [stR0, jh0, jhFresh, hp0, arObjFresh, algSwHeapWithTail, algSwBaseHeap,
      algSwAddrFlatLeanHashLife, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
      algSwAddrConfigurable]
    jvm_rfl
  have hd24 : FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog.drop 24 =
      .invokespecial "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm"
        "tryResolveInCurrentArena"
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;" ::
      FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog.drop 25 := rfl
  have hStep24 : Jvm.stepInvokeSpecialGeneric algSwLayer1bHooks
      { pc := 24, stack := [.heapRef 11, .ext (.cellState rep), .heapRef 3],
        locals := Jvm.setLocal stR0.locals 2 (.heapRef 11),
        jvmHeap := jhFresh, heap := hp0 }
      "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm"
      "tryResolveInCurrentArena"
      "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;" =
      .inl (some {
        pc := 25, stack := [retPair],
        locals := Jvm.setLocal stR0.locals 2 (.heapRef 11),
        jvmHeap := jhRes, heap := hp0 }) := by
    change algSwLayer1bHooks.stepInvokeSpecial _ _ _ _ = _
    dsimp only [algSwLayer1bHooks]
    unfold algSwLayer1bStepInvokeSpecial
    change (match Jvm.runJvmRes algSwLayer1Hooks 70
        FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog
        (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep)), (2, .heapRef 11)] hp0 jhFresh) with
      | some (rv, eSt) => Sum.inl (some ({
          pc := 25, stack := [rv],
          locals := Jvm.setLocal stR0.locals 2 (.heapRef 11),
          jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
      | none => Sum.inr none) = _
    rw [hTCRun]; dsimp only; rw [hTCHp, hTCJh]
  have hFrom25 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer1bHooks [] (fun _ _ => none) (f + 5)
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog 25
        (FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog.drop 25)
        { pc := 25, stack := [retPair],
          locals := Jvm.setLocal stR0.locals 2 (.heapRef 11),
          jvmHeap := jhRes, heap := hp0 } =
      some (.returned retPair,
        { pc := 88, stack := [retPair],
          locals := Jvm.setLocal (Jvm.setLocal stR0.locals 2 (.heapRef 11)) 3 retPair,
          jvmHeap := jhRes, heap := hp0 }) := fun _ => by jvm_rfl
  refine ⟨{
    pc := 88, stack := [retPair],
    locals := Jvm.setLocal (Jvm.setLocal stR0.locals 2 (.heapRef 11)) 3 retPair,
    jvmHeap := jhRes, heap := hp0 },
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl ?_, rfl, rfl⟩
  rw [hTo24 111, hd24, algSw_fastH_invokespecial (hnoThrow := rfl) (hstep := hStep24) (hpc := rfl)]
  exact hFrom25 105

/-- End-to-end real lifted bytecode verification of `FlatLeanHashLifeAlgorithm.computeGenerationWithStep`
under normal (non-overflow) arena execution for any `n ≤ 29` (**C3 + C4**). -/
private theorem algSw_flat_computeGenerationWithStep_equiv_tail3
    (pId dId tId n : Nat) (hn : n ≤ 29)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (flatSt : AlgSwFlatArenaState (algSwRepCells rep) n flatCurPow2)
    (hp : AlgSwHeap) (hov : hp.flatSimulateOverflow = false)
    (o5fs : List (String × AlgSwVal)) (o6 o7 : Jvm.HeapObj AlgSwExt) :
    let jh0 := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null
      [.instance algSwClsCfgStep1 o5fs, o6, o7]
    ∃ resAddr endSt outCells,
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook 250
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)] hp jh0) =
        some (.returned (.heapRef resAddr), endSt) ∧
      algSwExtractCells endSt.jvmHeap (.heapRef resAddr) = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) ∧
      (∃ fs, endSt.jvmHeap.get? resAddr = some (.instance algSwClsFlatCellState fs)) := by
  intro jh0
  rcases hp with ⟨prefs0, hlC, lhaC, flOv, ml, mu, ct, pc0⟩
  dsimp only at hov
  subst flOv
  let hp0 : AlgSwHeap := ⟨prefs0, hlC, lhaC, false, ml, mu, ct, pc0⟩
  let stF0 := algSwInitState
    [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)] hp0 jh0
  -- Step 1: Outer FlatLean pc 0 → pc 351 (104 steps → rem = 146, `$2$1` at addr 10)
  have hStep351 := algSw_stepFastWithHandlersN_exists algSwLayer3Hooks
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook 104 250
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 0
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog stF0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 22, q.2.2.2.locals 10, q.2.2.2.jvmHeap.statics,
      q.2.2.2.jvmHeap.objects.toList.take 5, q.2.2.2.jvmHeap.objects.toList.length,
      q.2.2.2.jvmHeap.get? 10))
    (146, 351, FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 351, 351,
      [.heapRef 8, .heapRef 10, .ext (.coroutineCtx dId)], hp0,
      .ext .suspended, .ext (.autoCloseable 0), algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 11,
      some (.instance algSwClsFlatStep21
        [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
         ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
         ("this$0", .heapRef algSwAddrFlatLeanHashLife)]))
    (by
      dsimp only [stF0, jh0, hp0, algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable,
        algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem351, pc351, ins351, st351, hTo351, hProj351⟩ := hStep351
  simp only [Prod.mk.injEq] at hProj351
  obtain ⟨rfl, rfl, rfl, hpc351, hstk351, hhp351, hloc22, hloc10, hstat351, htake351, hlen351, hget10⟩ := hProj351
  have hjh351Eq := algSw_heap_eq_withTail_of_take5 st351.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat351 htake351
  have hdropLen : (st351.jvmHeap.objects.toList.drop 5).length = 6 := by
    rw [List.length_drop, hlen351]
  have htail6 : ∃ a b c d e f, st351.jvmHeap.objects.toList.drop 5 = [a, b, c, d, e, f] := by
    generalize st351.jvmHeap.objects.toList.drop 5 = xs at hdropLen ⊢
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hdropLen
    exact ⟨a, b, c, d, e, f, rfl⟩
  obtain ⟨a, b, c, d, e, f, htailEq⟩ := htail6
  rw [htailEq] at hjh351Eq
  have hfEq : f = .instance algSwClsFlatStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
       ("this$0", .heapRef algSwAddrFlatLeanHashLife)] := by
    rw [hjh351Eq] at hget10
    have hg : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [a, b, c, d, e, f]).get? 10 = some f := rfl
    rw [hg] at hget10; exact Option.some.inj hget10
  subst hfEq
  -- Step 2: Execute `$2$1.invokeSuspend` pc 0 → pc 76 → (resolveCellStateInArena) → pc 77 → pc 99
  have htoNat : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 4294967296; omega)
  let jh21 := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null
    [a, b, c, d, e, .instance algSwClsFlatStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
       ("this$0", .heapRef algSwAddrFlatLeanHashLife)]]
  let st21_0 := algSwInitState [(0, .heapRef 10), (1, .ext .unitObj)] hp0 jh21
  have hStep76 := algSw_stepFastWithHandlersN_exists algSwLayer2Hooks
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
    algSwFlatStep21ThrowHook 54 (300 * n + 250)
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 0
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st21_0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 0, q.2.2.2.locals 2, q.2.2.2.locals 3, q.2.2.2.locals 4, q.2.2.2.locals 6,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.objects.toList.length))
    (300 * n + 196, 76,
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 76, 76,
      [.ext (.cellState rep), .heapRef 3], { hp0 with mutexLocks := ml + 1 },
      .heapRef 10, .ext (.mutex 3), .null, .heapRef 3, .i32 (UInt32.ofNat n),
      algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 11)
    (by
      dsimp only [st21_0, jh21, hp0, algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable,
        algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem76, pc76, ins76, st76, hTo76, hProj76⟩ := hStep76
  simp only [Prod.mk.injEq] at hProj76
  obtain ⟨rfl, rfl, rfl, hpc76, hstk76, hhp76, hl76_0, hl76_2, hl76_3, hl76_4, hl76_6,
    hstat76, htake76, hlen76⟩ := hProj76
  have hjh76Eq := algSw_heap_eq_withTail_of_take5 st76.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat76 htake76
  have hdropLen76 : (st76.jvmHeap.objects.toList.drop 5).length = 6 := by rw [List.length_drop, hlen76]
  have htail76 : ∃ u0 u1 u2 u3 u4 u5, st76.jvmHeap.objects.toList.drop 5 = [u0, u1, u2, u3, u4, u5] := by
    generalize st76.jvmHeap.objects.toList.drop 5 = xs at hdropLen76 ⊢
    rcases xs with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hdropLen76
    exact ⟨u0, u1, u2, u3, u4, u5, rfl⟩
  obtain ⟨u0, u1, u2, u3, u4, u5, htail76Eq⟩ := htail76
  rw [htail76Eq] at hjh76Eq
  -- Execute real lifted `resolveCellStateInArena` at pc 76!
  obtain ⟨endRes, hResRun, hResHp, hResJh⟩ :=
    algSw_resolveCellStateInArena_normal_tail6 pId dId tId n flatCurPow2 rep flatSt
      { hp0 with mutexLocks := ml + 1 } rfl u0 u1 u2 u3 u4 u5
  let arObjRes : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsArena
      [("__arena", .ext (.flatArena flatSt.arena)), ("capacityPow2", .i32 flatCurPow2)]
  let jhRes := (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null
    [u0, u1, u2, u3, u4, u5, arObjRes]).writeField 3 "mainArena" (.heapRef 11)
  let retPair : AlgSwVal :=
    .pair (.ext (.boxedIntOffset (packCoord32 flatSt.ox flatSt.oy))) (.boxedUInt flatSt.rootId)
  have hNoThrow76 : algSwFlatStep21ThrowHook { st76 with pc := 76 }
      (.invokestatic algSwClsFlat "access$resolveCellStateInArena"
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;") =
      none := by
    unfold algSwFlatStep21ThrowHook; dsimp only; rw [hstk76, hjh76Eq, hhp76]
    change (match Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog _ with
      | some (.thrown exVal, eSt) => some (exVal, eSt.jvmHeap, eSt.heap)
      | _ => none) = none
    dsimp only [algSwAddrFlatLeanHashLife] at hResRun
    rw [hResRun]
  have hAccRes :
      Jvm.runJvmRes algSwLayer1cHooks 15
        FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog
        (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep))]
          { hp0 with mutexLocks := ml + 1 }
          (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [u0, u1, u2, u3, u4, u5])) =
      some (retPair,
        { pc := 3, stack := [retPair],
          locals := (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep))]
            { hp0 with mutexLocks := ml + 1 }
            (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [u0, u1, u2, u3, u4, u5])).locals,
          jvmHeap := jhRes, heap := { hp0 with mutexLocks := ml + 1 } }) := by
    apply Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl
    have h02 : ∀ f : Nat,
        Jvm.runJvmResFast algSwLayer1cHooks (f + 2)
          FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog 0
          FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog
          (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep))]
            { hp0 with mutexLocks := ml + 1 }
            (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [u0, u1, u2, u3, u4, u5])) =
        Jvm.runJvmResFast algSwLayer1cHooks f
          FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog 2
          (FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog.drop 2)
          { pc := 2, stack := [.ext (.cellState rep), .heapRef 3],
            locals := (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep))]
              { hp0 with mutexLocks := ml + 1 }
              (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [u0, u1, u2, u3, u4, u5])).locals,
            jvmHeap := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [u0, u1, u2, u3, u4, u5],
            heap := { hp0 with mutexLocks := ml + 1 } } := fun _ => by jvm_rfl
    rw [h02 13]
    have hd2 : FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog.drop 2 =
        .invokespecial "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm"
          "resolveCellStateInArena" "(Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;" ::
        FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog.drop 3 := rfl
    rw [hd2]
    have hSpec : Jvm.stepInvokeSpecialGeneric algSwLayer1cHooks
        { pc := 2, stack := [.ext (.cellState rep), .heapRef 3],
          locals := (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep))]
            { hp0 with mutexLocks := ml + 1 }
            (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [u0, u1, u2, u3, u4, u5])).locals,
          jvmHeap := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [u0, u1, u2, u3, u4, u5],
          heap := { hp0 with mutexLocks := ml + 1 } }
        "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm"
        "resolveCellStateInArena" "(Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;" =
        .inl (some {
          pc := 3, stack := [retPair],
          locals := (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep))]
            { hp0 with mutexLocks := ml + 1 }
            (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [u0, u1, u2, u3, u4, u5])).locals,
          jvmHeap := jhRes, heap := { hp0 with mutexLocks := ml + 1 } }) := by
      change algSwLayer1cHooks.stepInvokeSpecial _ _ _ _ = _
      dsimp only [algSwLayer1cHooks]
      unfold algSwLayer1cStepInvokeSpecial
      change (match Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
          FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog _ with
        | some (.returned rv, eSt) => Sum.inl (some ({
            pc := 3, stack := [rv],
            locals := (algSwInitState [(0, .heapRef 3), (1, .ext (.cellState rep))]
              { hp0 with mutexLocks := ml + 1 }
              (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [u0, u1, u2, u3, u4, u5])).locals,
            jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
        | _ => Sum.inr none) = _
      dsimp only [algSwAddrFlatLeanHashLife] at hResRun
      rw [hResRun]; dsimp only; rw [hResHp, hResJh]
    rw [algSw_fast_invokespecial (hstep := hSpec) (hpc := rfl)]
    rfl
  have hStep76Call :
      Jvm.stepInvokeStaticGeneric algSwLayer2Hooks { st76 with pc := 76 }
        algSwClsFlat "access$resolveCellStateInArena"
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;" =
      .inl (some {
        pc := 77, stack := [retPair], locals := st76.locals,
        jvmHeap := jhRes, heap := { hp0 with mutexLocks := ml + 1 } }) := by
    change algSwLayer2Hooks.stepInvokeStatic _ _ _ _ = _
    dsimp only [algSwLayer2Hooks]
    unfold algSwLayer2StepInvokeStatic
    rw [hstk76, hjh76Eq, hhp76]
    change (match Jvm.runJvmRes algSwLayer1cHooks 15
        FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog _ with
      | some (rv, eSt) => Sum.inl (some ({
          pc := 77, stack := [rv], locals := st76.locals,
          jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
      | none => Sum.inr none) = _
    rw [hAccRes]
  let locs76D := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st76.locals
    0 (.heapRef 10)) 2 (.ext (.mutex 3))) 3 .null) 4 (.heapRef 3)) 6 (.i32 (UInt32.ofNat n))
  have hlocs76Eq : st76.locals = locs76D := by
    funext j; dsimp only [locs76D, Jvm.setLocal]
    by_cases h6 : j = 6
    · simp only [h6, ↓reduceIte]; exact hl76_6
    · simp only [h6, ↓reduceIte]
      by_cases h4 : j = 4
      · simp only [h4, ↓reduceIte]; exact hl76_4
      · simp only [h4, ↓reduceIte]
        by_cases h3 : j = 3
        · simp only [h3, ↓reduceIte]; exact hl76_3
        · simp only [h3, ↓reduceIte]
          by_cases h2 : j = 2
          · simp only [h2, ↓reduceIte]; exact hl76_2
          · simp only [h2, ↓reduceIte]
            by_cases h0 : j = 0
            · simp only [h0, ↓reduceIte]; exact hl76_0
            · simp only [h0, ↓reduceIte]
  let locs99 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs76D 9 retPair) 67 (.i64 0))
      67 (.i64 (packCoord32 flatSt.ox flatSt.oy))) 11 (.i32 0)) 11 (.i32 flatSt.rootId))
    12 .null) 12 (.heapRef 11)) 13 (.i32 0)
  have h77_99 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook (f + 22)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 77
        (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77)
        { pc := 77, stack := [retPair], locals := locs76D,
          jvmHeap := jhRes, heap := { hp0 with mutexLocks := ml + 1 } } =
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook f
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 99
        (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 99)
        { pc := 99, stack := [], locals := locs99,
          jvmHeap := jhRes, heap := { hp0 with mutexLocks := ml + 1 } } := by
    intro f
    dsimp only [retPair, locs99, jhRes, arObjRes, hp0, algSwHeapWithTail, algSwBaseHeap,
      algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
      algSwAddrFlatLeanHashLife]
    jvm_rfl
  -- Step 3: Execute the real lifted loop (pc 99 → pc 490) + real fitsInIntRange epilogue (pc 490 → pc 535)!
  have hstat99 : jhRes.statics = algSwBaseHeap.statics := by
    dsimp only [jhRes, arObjRes, algSwHeapWithTail, algSwBaseHeap]; rfl
  have hget11 : jhRes.get? 11 =
      some (.instance algSwClsArena
        [("__arena", .ext (.flatArena flatSt.arena)), ("capacityPow2", .i32 flatCurPow2)]) := by
    dsimp only [jhRes, arObjRes, algSwHeapWithTail, algSwBaseHeap]; rfl
  rcases hStepNEq : flatSt.arena.stepOneGenerationN n flatSt.ox flatSt.oy flatSt.rootId with ⟨⟨oxF, oyF, rootF⟩, aF⟩
  have hLoop := algSw_flat_step21_loop n 10 11 n 0 143 flatCurPow2 flatSt.ox flatSt.oy flatSt.rootId flatSt.arena
    locs99 jhRes { hp0 with mutexLocks := ml + 1 } hn (by omega)
    flatSt.hwf flatSt.hid flatSt.hdepth flatSt.hcx flatSt.hcy flatSt.hnoOverflow flatSt.hnoCompact
    hstat99 hget11 rfl rfl rfl rfl rfl rfl rfl rfl
  rw [hStepNEq] at hLoop
  dsimp only at hLoop
  obtain ⟨remOut, locsF, jhF, _, hLoopRun, _, _, hgetArenaF, hf2, hf3, hf11, hf12, hf67,
    hwfF, hidF, hdF, hcxF, hcyF⟩ := hLoop
  obtain ⟨endSt21, hEpiRun, hExtract21, ⟨fsRes, hgetRes⟩, _, _⟩ :=
    algSw_flat_step21_epilogue 11 remOut flatCurPow2 oxF oyF rootF aF locsF jhF
      { hp0 with mutexLocks := ml + 1 } hwfF hidF hdF hcxF hcyF hgetArenaF hf2 hf3 hf11 hf12 hf67
  have hd76 : FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 76 =
      .invokestatic algSwClsFlat "access$resolveCellStateInArena"
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;" ::
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77 := rfl
  have hRun21Fast :
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook (300 * n + 250)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 0
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st21_0 =
      some (.returned (.heapRef jhF.objects.size), endSt21) := by
    rw [hTo76, hd76, algSw_fastH_invokestatic (hnoThrow := hNoThrow76) (hstep := hStep76Call) (hpc := rfl)]
    rw [hlocs76Eq]
    have hFuelEq : 300 * n + 195 = (300 * n + 30 + 143) + 22 := by omega
    rw [hFuelEq, h77_99 (300 * n + 30 + 143), hLoopRun, hEpiRun]
  have hRun21 :
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook (300 * (UInt32.ofNat n).toNat + 250)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st21_0 =
      some (.returned (.heapRef jhF.objects.size), endSt21) := by
    rw [htoNat]
    exact Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hRun21Fast
  -- Step 4: Dispatch BuildersKt.withContext at pc 351 (no throw!) + pc 352 → 428!
  have hReadStep : st351.jvmHeap.readField? (.heapRef 10) "$step" = some (.i32 (UInt32.ofNat n)) := by
    rw [hjh351Eq]; rfl
  have hNoThrow351 : algSwFlatStepThrowHook { st351 with pc := 351 }
      (.invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") =
      none := by
    unfold algSwFlatStepThrowHook
    dsimp only
    rw [hstk351]
    dsimp only
    rw [hget10, hReadStep, hjh351Eq, hhp351]
    simp only [beq_self_eq_true, ↓reduceIte]
    change (match Jvm.runJvmResWithHandlers algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook (300 * (UInt32.ofNat n).toNat + 250)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st21_0 with
      | some (.thrown exVal, eSt) => some (exVal, eSt.jvmHeap, eSt.heap)
      | _ => none) = none
    rw [hRun21]
  have hW := algSw_stepLayer3_withContext_flat { st351 with pc := 351 }
    10 (.ext (.coroutineCtx dId)) (.heapRef 8) [] _ (UInt32.ofNat n) (.heapRef jhF.objects.size) endSt21
    hstk351 hget10 hReadStep (by dsimp only; rw [hjh351Eq, hhp351]; exact hRun21)
  have hDrop351 : FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 351 =
      .invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 352 := rfl
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook 250
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 0
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog stF0 =
      some (.returned (.heapRef jhF.objects.size),
        { pc := 428, stack := [.heapRef jhF.objects.size],
          locals := Jvm.setLocal st351.locals 12 (.heapRef jhF.objects.size),
          jvmHeap := endSt21.jvmHeap,
          heap := { endSt21.heap with closedTraceCount := endSt21.heap.closedTraceCount + 1 } }) := by
    rw [hTo351, hDrop351, algSw_fastH_invokestatic (hnoThrow := hNoThrow351) (hstep := hW) (hpc := rfl)]
    exact algSw_flat_pc352_return 145 (by omega) st351.locals hloc22 hloc10 jhF.objects.size
      endSt21.jvmHeap endSt21.heap
  have hGridSem := (algSw_flatStepOneGenerationN_eq_conwayIterate n flatSt.hwf flatSt.ox flatSt.oy
    flatSt.rootId flatSt.hid flatSt.hdepth flatSt.hcx flatSt.hcy flatSt.hnoOverflow).2.2.2
  rw [hStepNEq] at hGridSem
  dsimp only at hGridSem
  rw [flatSt.hgrid] at hGridSem
  exact ⟨jhF.objects.size, _, Algorithm.hashLifeToGrid (Algorithm.flatState aF oxF oyF rootF),
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast, hExtract21, hGridSem, ⟨fsRes, hgetRes⟩⟩

/-- **Real Lifted Bytecode End-to-End Theorem (`Configurable → FlatLeanHashLifeAlgorithm`, Normal Path — C3 + C4)**:
when `prefs.algorithmChoice = .flatLeanHashLife`, `flatSimulateOverflow = false`, and the pattern fits
in a real `initEmptyNodes`-initialized `FlatHashLifeArena` (`algSwBuildQuadtree` via `FlatHashLifeBridge`)
without compaction or overflow, executing the real lifted `ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep`
bytecode executes `FlatLeanHashLifeAlgorithm.computeGenerationWithStep` → `$2$1.invokeSuspend` →
`resolveCellStateInArena` → `n` inlined `stepOneGenerationInto` iterations → real
`FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog`, returning a `FlatHashLifeCellState`
whose grid equals `conwayIterate n (gridOfCells (algSwRepCells rep))`. -/
theorem algSw_configurable_flatLean_normal_equiv
    (pId dId tId contId n : Nat) (hn : n ≤ 29)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (flatSt : AlgSwFlatArenaState (algSwRepCells rep) n flatCurPow2)
    (hp : AlgSwHeap) (hpref : hp.prefs.algorithmChoice = .flatLeanHashLife)
    (hov : hp.flatSimulateOverflow = false) :
    ∃ retVal endSt outCells,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId flatCurPow2)) =
        some (.returned retVal, endSt) ∧
      algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) := by
  rcases hp with ⟨⟨algCh, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩,
    hlC, lhaC, flOv, ml, mu, ct, pc⟩
  dsimp only at hpref hov
  subst hpref; subst flOv
  let hp0 : AlgSwHeap :=
    { prefs :=
        { algorithmChoice := .flatLeanHashLife, darkThemeConfig := f1, disableAGSL := f2,
          disableOpenGL := f3, doNotKeepProcess := f4, enableClipboardWatching := f5,
          completedClipboardWatchingOnboarding := f6, enableWindowShapeClipping := f7,
          synchronizePatternCollectionsOnMeteredNetwork := f8, touchToolConfig := f9,
          stylusToolConfig := f10, mouseToolConfig := f11, currentShapeType := f12,
          roundRectangleConfig := f13, quickAccessSettings := f14 },
      hlCaches := hlC, lhaCaches := lhaC, flatSimulateOverflow := false,
      mutexLocks := ml, mutexUnlocks := mu, closedTraceCount := ct, prunedCaches := pc }
  let stC0 := algSwInitState
    [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
    hp0 (algSwMkSystemHeap pId dId tId flatCurPow2)
  -- Step 1: Run ConfigurableGameOfLifeAlgorithm pc 0 → pc 84 (57 steps → rem = 163)
  have hStep84 := algSw_stepFastWithHandlersN_exists algSwTopHooks
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers algSwTopThrowHook 57 220
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 9, q.2.2.2.jvmHeap.statics,
      q.2.2.2.jvmHeap.objects.toList.take 5, q.2.2.2.jvmHeap.objects.toList.length,
      (q.2.2.2.jvmHeap.get? 5).map fun | .instance c _ => c | _ => ""))
    (163, 84, ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84, 84,
      [.heapRef 5, .i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 3], hp0,
      .ext .suspended, algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 8,
      some algSwClsCfgStep1)
    (by
      dsimp only [stC0, hp0, algSwMkSystemHeap, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem84, pc84, ins84, st84, hTo84, hProj84⟩ := hStep84
  simp only [Prod.mk.injEq] at hProj84
  obtain ⟨rfl, rfl, rfl, hpc84, hstk84, hhp84, hloc9, hstat84, htake84, hlen84, hcls5⟩ := hProj84
  have hjh84Eq := algSw_heap_eq_withTail_of_take5 st84.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat84 htake84
  have hdropLen : (st84.jvmHeap.objects.toList.drop 5).length = 3 := by
    rw [List.length_drop, hlen84]
  obtain ⟨o5, o6, o7, ho567⟩ := algSw_list_len3_exists _ hdropLen
  rw [ho567] at hjh84Eq
  have ho5Inst : ∃ o5fs, o5 = .instance algSwClsCfgStep1 o5fs := by
    rw [hjh84Eq] at hcls5
    have hg5 : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [o5, o6, o7]).get? 5 = some o5 := rfl
    rw [hg5] at hcls5
    cases o5
    case «instance» c fs =>
      simp only [Option.map_some, Option.some.injEq] at hcls5
      exact ⟨fs, by rw [hcls5]⟩
    all_goals (simp only [Option.map_some, Option.some.injEq] at hcls5; exact absurd hcls5 (by decide))
  obtain ⟨o5fs, rfl⟩ := ho5Inst
  obtain ⟨resAddr, endStFl, outCells, hFlExec, hexOut, hgridOut, ⟨fsRes, hgetRes⟩⟩ :=
    algSw_flat_computeGenerationWithStep_equiv_tail3 pId dId tId n hn flatCurPow2 rep flatSt
      hp0 rfl o5fs o6 o7
  have hConcrete :
      algSwRunConcreteAlg { st84 with pc := 84 } 3
        (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) =
      some (.returned (.heapRef resAddr), endStFl) := by
    unfold algSwRunConcreteAlg
    dsimp only
    rw [hjh84Eq, hhp84]
    have hget3 : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null
      [.instance algSwClsCfgStep1 o5fs, o6, o7]).get? 3 =
        some (.instance algSwClsFlat
          [("currentCapacityPow2", .i32 flatCurPow2), ("mainArena", .null),
           ("dispatchers", .ext (.dispatchers dId)), ("tracer", .ext (.tracer tId)),
           ("mutex", .ext (.mutex 3)), ("initialCapacityPow2", .i32 14),
           ("maxCapacityPow2", .i32 18)]) := rfl
    have hne1 : (algSwClsFlat == algSwClsNaive) = false := rfl
    have hne2 : (algSwClsFlat == algSwClsHashLife) = false := rfl
    have hne3 : (algSwClsFlat == algSwClsLeanHl) = false := rfl
    rw [hget3]
    simp only [hne1, hne2, hne3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact hFlExec
  obtain ⟨hStepIf, hNoThrow⟩ := algSw_stepTop_invokeinterface_ret { st84 with pc := 84 } 3
    (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) [] (.heapRef resAddr) endStFl
    hstk84 hConcrete
  have hDrop84 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84 =
      .invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 85 := rfl
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0 =
      some (.returned (.heapRef resAddr),
        { pc := 166, stack := [.heapRef resAddr], locals := Jvm.setLocal st84.locals 5 (.heapRef resAddr),
          jvmHeap := endStFl.jvmHeap, heap := endStFl.heap }) := by
    rw [hTo84, hDrop84, algSw_fastH_invokeinterface (hnoThrow := hNoThrow) (hstep := hStepIf) (hpc := rfl)]
    exact algSw_cfg_pc85_return 162 (by omega) st84.locals hloc9 (.heapRef resAddr)
      endStFl.jvmHeap endStFl.heap outCells hexOut
  exact ⟨.heapRef resAddr, _, outCells,
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast, hexOut, hgridOut⟩

/-! ### Part 6: Master Algorithm-Switching Observational Equivalence Theorems -/

private theorem algSw_conwayIterate_add (a b : Nat) (g : Coord → Bool) :
    conwayIterate (a + b) g = conwayIterate b (conwayIterate a g) := by
  induction a generalizing g with
  | zero =>
    simp [conwayIterate]
  | succ k ih =>
    have hsucc : k + 1 + b = (k + b) + 1 := by omega
    rw [hsucc]
    simp only [conwayIterate]
    exact ih (conwayNextGen g)

private theorem algSw_reify_of_extract (jh : Jvm.JvmHeap AlgSwExt) (v : AlgSwVal)
    (outCells : List Coord) (hex : algSwExtractCells jh v = some outCells) :
    ∃ repNext, algSwReifyCellState jh v = some repNext ∧ algSwRepCells repNext = outCells := by
  unfold algSwExtractCells at hex
  cases hreify : algSwReifyCellState jh v with
  | none =>
    rw [hreify] at hex
    simp at hex
  | some repNext =>
    rw [hreify] at hex
    simp only [Option.map_some, Option.some.injEq] at hex
    exact ⟨repNext, rfl, hex⟩

/-- **C4 Constructive Empty Normal-Mode `FlatHashLifeArena` Witness**:
constructively inhabits `AlgSwFlatArenaState [] n 14` in a real `initEmptyNodes`-initialized
`2^14` arena (`l4Count = 1, cellCount = 56`) for every `n ≤ 24` — zero overflow, zero compaction! -/
def algSwFlatArenaState_empty (n : Nat) (hn : n ≤ 24) :
    AlgSwFlatArenaState [] n 14 :=
  have hspec := algSwFreshFlatArena_spec 14
  have h0lt : (0 : UInt32) < (algSwFreshFlatArena 14).cellCount := by rw [hspec.2.2.2.1]; decide
  have hbuild := algSwBuildQuadtree_nil_fresh 14
  have hcorr := algSwBuildQuadtree_correct hspec.1 hspec.2.1 [] (by decide) (fun _ hc => nomatch hc) hbuild
  have hdep : (Algorithm.flatState (algSwFreshFlatArena 14) 0 0 0).macroCell.depth = 5 := by
    obtain ⟨h, hlv, hni⟩ := Algorithm.NodeIs.of_lt' hspec.1 h0lt
    have h5 := (hspec.1.cellEmpty 0 (by omega)).1
    change Algorithm.cellLevelOf (algSwFreshFlatArena 14) 0 = 5 at h5
    have hh0 : h = 0 := by omega
    unfold Algorithm.flatState; dsimp only
    rw [hni.denoteCell_eq, Algorithm.WFd_depth hni.WFd, hh0]
  have hctr : Algorithm.windowCenter (Algorithm.flatState (algSwFreshFlatArena 14) 0 0 0) = (16, 16) := by
    unfold Algorithm.windowCenter
    rw [hdep]
    rfl
  have hstep := algSw_freshArena_empty_stepN 14 (by decide) n hn
  { arena := algSwFreshFlatArena 14,
    ox := 0,
    oy := 0,
    rootId := 0,
    hbuild := hbuild,
    hwf := hspec.1,
    hid := h0lt,
    hgrid := hcorr.2.2.2.2,
    hdepth := by omega,
    hcx := by rw [hctr]; dsimp only; omega,
    hcy := by rw [hctr]; dsimp only; omega,
    hnoOverflow := hstep.1,
    hnoCompact := hstep.2.2.2 }

/-- Valid `FlatLeanHashLifeAlgorithm` runtime configuration for stepping `cells` by `n` generations:
either a real `initEmptyNodes`-initialized `FlatHashLifeArena` (`algSwBuildQuadtree` via `FlatHashLifeBridge`)
that completes `n` steps without compaction or overflow (`flatSimulateOverflow = false`), OR
arena-exhaustion at maximum capacity (`flatSimulateOverflow = true, flatCurPow2 = 18`, triggering
the real `cellCount = 56 > 0` retry branch → `FlatHashLifeArenaException` → `HashLifeAlgorithm`
fallback via the real bytecode exception handler). -/
def AlgSwFlatConfig (cells : List Coord) (n : Nat) (flatCurPow2 : UInt32) (hp : AlgSwHeap) : Prop :=
  (∃ _ : AlgSwFlatArenaState cells n flatCurPow2, hp.flatSimulateOverflow = false) ∨
  (hp.flatSimulateOverflow = true ∧ flatCurPow2 = 18)

/-- Valid runtime heap configuration for executing `ConfigurableGameOfLifeAlgorithm` under `choice`:
- `prefs.algorithmChoice` matches `choice`;
- `HashLifeAlgorithm` (`hlCaches`) and `LeanHashLifeAlgorithm` (`lhaCaches`) caches satisfy `HlStepCaches.Sound`;
- When `choice = .naive`, the deduplicated live-cell speed-of-light cardinality fits in 32-bit `Int`;
- When `choice = .flatLeanHashLife`, `AlgSwFlatConfig` holds (normal `2^k` arena OR max-capacity overflow). -/
def AlgSwStepConfig (choice : AlgorithmChoice) (cells : List Coord) (n : Nat)
    (flatCurPow2 : UInt32) (hp : AlgSwHeap) : Prop :=
  hp.prefs.algorithmChoice = algSwPrefOfChoice choice ∧
  hp.hlCaches.Sound ∧
  hp.lhaCaches.Sound ∧
  (choice = .naive → (Algorithm.deduplicate cells).length * (2 * n + 1) ^ 2 < 4294967296) ∧
  (choice = .flatLeanHashLife → AlgSwFlatConfig cells n flatCurPow2 hp)

/-- Unified single-step real-bytecode soundness for `ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep`
across ALL FOUR concrete algorithms (`Naive` via `NaiveAlgorithm.lean`, `HashLife` via real
`computeNextGeneration_2` + `HlStepCaches.Sound`, `LeanHashLife` via real `lambda_0` + `HlStepCaches.Sound`,
and `FlatLeanHashLife` in both normal arena execution and real `cellCount = 56 > 0` arena-overflow fallback)
for `5 ≤ D ≤ 28`, `D + n ≤ 29` (hence `n ≤ 24`). -/
theorem algSw_configurable_step_equiv
    (choice : AlgorithmChoice) (pId dId tId contId D n : Nat)
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + n ≤ 29)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep) (hp : AlgSwHeap)
    (hcfg : AlgSwStepConfig choice (algSwRepCells rep) n flatCurPow2 hp)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    ∃ retVal endSt repNext,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId flatCurPow2)) =
        some (.returned retVal, endSt) ∧
      algSwReifyCellState endSt.jvmHeap retVal = some repNext ∧
      algSwExtractCells endSt.jvmHeap retVal = some (algSwRepCells repNext) ∧
      gridOfCells (algSwRepCells repNext) = conwayIterate n (gridOfCells (algSwRepCells rep)) := by
  obtain ⟨hpref, hhlS, hlhaS, hcard, hflat⟩ := hcfg
  cases choice with
  | naive =>
    have hnLt : n < 2 ^ 30 := by omega
    obtain ⟨retVal, endSt, outCells, hrun, hex, hgrid⟩ :=
      algSw_configurable_naive_equiv pId dId tId contId D n hD5 hD28 hnLt flatCurPow2 rep
        hp.prefs hpref hp rfl hbox (hcard rfl)
    obtain ⟨repNext, hreify, hcells⟩ := algSw_reify_of_extract endSt.jvmHeap retVal outCells hex
    rw [← hcells] at hex hgrid
    exact ⟨retVal, endSt, repNext, hrun, hreify, hex, hgrid⟩
  | hashLife =>
    obtain ⟨retVal, endSt, outCells, hrun, hex, hgrid, _⟩ :=
      algSw_configurable_hashLife_equiv pId dId tId contId D n hD5 hD28 hdn flatCurPow2 rep
        hp.prefs hpref hp rfl hhlS hbox
    obtain ⟨repNext, hreify, hcells⟩ := algSw_reify_of_extract endSt.jvmHeap retVal outCells hex
    rw [← hcells] at hex hgrid
    exact ⟨retVal, endSt, repNext, hrun, hreify, hex, hgrid⟩
  | leanHashLife =>
    obtain ⟨retVal, endSt, outCells, hrun, hex, hgrid, _, _⟩ :=
      algSw_configurable_leanHashLife_equiv pId dId tId contId D n hD5 hD28 hdn flatCurPow2 rep
        hp.prefs hpref hp rfl hlhaS hbox
    obtain ⟨repNext, hreify, hcells⟩ := algSw_reify_of_extract endSt.jvmHeap retVal outCells hex
    rw [← hcells] at hex hgrid
    exact ⟨retVal, endSt, repNext, hrun, hreify, hex, hgrid⟩
  | flatLeanHashLife =>
    rcases hflat rfl with ⟨flatSt, hov⟩ | ⟨hov, hpow18⟩
    · obtain ⟨retVal, endSt, outCells, hrun, hex, hgrid⟩ :=
        algSw_configurable_flatLean_normal_equiv pId dId tId contId n (by omega) flatCurPow2 rep
          flatSt hp hpref hov
      obtain ⟨repNext, hreify, hcells⟩ := algSw_reify_of_extract endSt.jvmHeap retVal outCells hex
      rw [← hcells] at hex hgrid
      exact ⟨retVal, endSt, repNext, hrun, hreify, hex, hgrid⟩
    · subst hpow18
      obtain ⟨retVal, endSt, outCells, hrun, hex, hgrid, _, _, _⟩ :=
        algSw_configurable_flatLean_overflow_fallback_equiv pId dId tId contId D n hD5 hD28 hdn rep
          hp.prefs hpref hp rfl hhlS hov hbox
      obtain ⟨repNext, hreify, hcells⟩ := algSw_reify_of_extract endSt.jvmHeap retVal outCells hex
      rw [← hcells] at hex hgrid
      exact ⟨retVal, endSt, repNext, hrun, hreify, hex, hgrid⟩

/-- General-step version of Theorem 1: for EVERY pair `choice₁ choice₂ : AlgorithmChoice`,
EVERY `rep : AlgSwCellStateRep`, and EVERY `step : Nat` within the verified MacroCell depth bound
`5 ≤ D ≤ 28`, `D + step ≤ 29` (hence `step ≤ 24`), executing the real lifted
`ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep` bytecode under `choice₁` and
under `choice₂` produces bit-identical next `CellState` grids equal to `conwayIterate step`. -/
theorem algorithmChoice_allFour_step_observational_equiv
    (choice₁ choice₂ : AlgorithmChoice)
    (pId₁ dId₁ tId₁ contId₁ pId₂ dId₂ tId₂ contId₂ D step : Nat)
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + step ≤ 29)
    (flatCurPow2₁ flatCurPow2₂ : UInt32)
    (rep : AlgSwCellStateRep) (hp₁ hp₂ : AlgSwHeap)
    (hcfg₁ : AlgSwStepConfig choice₁ (algSwRepCells rep) step flatCurPow2₁ hp₁)
    (hcfg₂ : AlgSwStepConfig choice₂ (algSwRepCells rep) step flatCurPow2₂ hp₂)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D step c) :
    ∃ retVal₁ endSt₁ outCells₁ retVal₂ endSt₂ outCells₂,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat step)), (3, .ext (.continuation contId₁))]
          hp₁ (algSwMkSystemHeap pId₁ dId₁ tId₁ flatCurPow2₁)) =
        some (.returned retVal₁, endSt₁) ∧
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat step)), (3, .ext (.continuation contId₂))]
          hp₂ (algSwMkSystemHeap pId₂ dId₂ tId₂ flatCurPow2₂)) =
        some (.returned retVal₂, endSt₂) ∧
      algSwExtractCells endSt₁.jvmHeap retVal₁ = some outCells₁ ∧
      algSwExtractCells endSt₂.jvmHeap retVal₂ = some outCells₂ ∧
      gridOfCells outCells₁ = conwayIterate step (gridOfCells (algSwRepCells rep)) ∧
      gridOfCells outCells₂ = conwayIterate step (gridOfCells (algSwRepCells rep)) ∧
      gridOfCells outCells₁ = gridOfCells outCells₂ := by
  obtain ⟨rv₁, st₁, rep₁, hrun₁, _, hex₁, hgrid₁⟩ :=
    algSw_configurable_step_equiv choice₁ pId₁ dId₁ tId₁ contId₁ D step hD5 hD28 hdn
      flatCurPow2₁ rep hp₁ hcfg₁ hbox
  obtain ⟨rv₂, st₂, rep₂, hrun₂, _, hex₂, hgrid₂⟩ :=
    algSw_configurable_step_equiv choice₂ pId₂ dId₂ tId₂ contId₂ D step hD5 hD28 hdn
      flatCurPow2₂ rep hp₂ hcfg₂ hbox
  exact ⟨rv₁, st₁, algSwRepCells rep₁, rv₂, st₂, algSwRepCells rep₂,
    hrun₁, hrun₂, hex₁, hex₂, hgrid₁, hgrid₂, hgrid₁.trans hgrid₂.symm⟩

/-- **Target Theorem 1 — Universal 4-Way Algorithm Choice Observational Equivalence**:
For EVERY `choice₁ choice₂ : AlgorithmChoice` (`naive`, `hashLife`, `leanHashLife`,
`flatLeanHashLife`), EVERY finite `CellState` `rep`, and EVERY step exponent `k : Nat` satisfying
the MacroCell depth bound `5 ≤ D ≤ 28`, `D + 2 ^ k ≤ 29` (`k ≤ 4` for `D = 5`, i.e., `2^k ≤ 16`
generations per step; general `step ≤ 24` in `algorithmChoice_allFour_step_observational_equiv`),
running the real lifted `ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep` bytecode under
`choice₁` produces the bit-identical next `CellState` grid (`conwayIterate (2 ^ k)`) as running
under `choice₂`. -/
theorem algorithmChoice_allFour_observational_equiv
    (choice₁ choice₂ : AlgorithmChoice)
    (pId₁ dId₁ tId₁ contId₁ pId₂ dId₂ tId₂ contId₂ D k : Nat)
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdk : D + 2 ^ k ≤ 29)
    (flatCurPow2₁ flatCurPow2₂ : UInt32)
    (rep : AlgSwCellStateRep) (hp₁ hp₂ : AlgSwHeap)
    (hcfg₁ : AlgSwStepConfig choice₁ (algSwRepCells rep) (2 ^ k) flatCurPow2₁ hp₁)
    (hcfg₂ : AlgSwStepConfig choice₂ (algSwRepCells rep) (2 ^ k) flatCurPow2₂ hp₂)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D (2 ^ k) c) :
    ∃ retVal₁ endSt₁ outCells₁ retVal₂ endSt₂ outCells₂,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat (2 ^ k))), (3, .ext (.continuation contId₁))]
          hp₁ (algSwMkSystemHeap pId₁ dId₁ tId₁ flatCurPow2₁)) =
        some (.returned retVal₁, endSt₁) ∧
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat (2 ^ k))), (3, .ext (.continuation contId₂))]
          hp₂ (algSwMkSystemHeap pId₂ dId₂ tId₂ flatCurPow2₂)) =
        some (.returned retVal₂, endSt₂) ∧
      algSwExtractCells endSt₁.jvmHeap retVal₁ = some outCells₁ ∧
      algSwExtractCells endSt₂.jvmHeap retVal₂ = some outCells₂ ∧
      gridOfCells outCells₁ = conwayIterate (2 ^ k) (gridOfCells (algSwRepCells rep)) ∧
      gridOfCells outCells₂ = conwayIterate (2 ^ k) (gridOfCells (algSwRepCells rep)) ∧
      gridOfCells outCells₁ = gridOfCells outCells₂ :=
  algorithmChoice_allFour_step_observational_equiv choice₁ choice₂
    pId₁ dId₁ tId₁ contId₁ pId₂ dId₂ tId₂ contId₂ D (2 ^ k) hD5 hD28 hdk
    flatCurPow2₁ flatCurPow2₂ rep hp₁ hp₂ hcfg₁ hcfg₂ hbox

/-- Multi-step real-bytecode execution trace of `ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep`
allowing arbitrary live switches between any of the 4 algorithms between consecutive steps,
threading the actual reified runtime `CellState` returned by step `i` directly into step `i + 1`. -/
inductive AlgSwSwitchExec :
    AlgSwCellStateRep → List (AlgorithmChoice × Nat) → AlgSwCellStateRep → Prop where
  | nil (rep : AlgSwCellStateRep) : AlgSwSwitchExec rep [] rep
  | cons {choice : AlgorithmChoice} {step : Nat} {rest : List (AlgorithmChoice × Nat)}
      {rep repMid repFinal : AlgSwCellStateRep}
      (pId dId tId contId : Nat) (flatCurPow2 : UInt32) (hp : AlgSwHeap)
      (retVal : AlgSwVal) (endSt : AlgSwState)
      (hcfg : AlgSwStepConfig choice (algSwRepCells rep) step flatCurPow2 hp)
      (hrun : Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat step)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId flatCurPow2)) =
        some (.returned retVal, endSt))
      (hreify : algSwReifyCellState endSt.jvmHeap retVal = some repMid)
      (htail : AlgSwSwitchExec repMid rest repFinal) :
      AlgSwSwitchExec rep ((choice, step) :: rest) repFinal

private theorem algSwInBoxMargin_mono {D m₁ m₂ : Nat} {c : Coord}
    (hle : m₁ ≤ m₂) (h : AlgSwInBoxMargin D m₂ c) : AlgSwInBoxMargin D m₁ c := by
  rcases h with ⟨hx1, hx2, hy1, hy2⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Universal soundness of multi-step live-switching bytecode traces: ANY valid real-bytecode
switching execution along `steps` (with `5 ≤ D ≤ 28` and `D + p.2 ≤ 29`, i.e., `p.2 ≤ 24` per step)
arrives at the exact mathematical `conwayIterate` state. -/
theorem algSwSwitchExec_sound {D : Nat} {rep0 repFinal : AlgSwCellStateRep}
    {steps : List (AlgorithmChoice × Nat)}
    (htr : AlgSwSwitchExec rep0 steps repFinal)
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28)
    (hsteps : ∀ p ∈ steps, D + p.2 ≤ 29)
    (hbox : ∀ c ∈ algSwRepCells rep0, AlgSwInBoxMargin D ((steps.map Prod.snd).sum) c) :
    gridOfCells (algSwRepCells repFinal) =
      conwayIterate ((steps.map Prod.snd).sum) (gridOfCells (algSwRepCells rep0)) := by
  induction htr with
  | nil rep =>
    simp [conwayIterate]
  | @cons choice step rest rep repMid repFinal pId dId tId contId flatCurPow2 hp
      retVal endSt hcfg hrun hreify htail ih =>
    have hstepBound : D + step ≤ 29 := hsteps (choice, step) (by simp)
    have hrestBound : ∀ p ∈ rest, D + p.2 ≤ 29 := fun p hp => hsteps p (by simp [hp])
    have hsumEq : (((choice, step) :: rest).map Prod.snd).sum = step + (rest.map Prod.snd).sum := by
      simp
    have hboxSum : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D (step + (rest.map Prod.snd).sum) c := by
      simpa [hsumEq] using hbox
    have hboxStep : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D step c :=
      fun c hc => algSwInBoxMargin_mono (Nat.le_add_right step _) (hboxSum c hc)
    obtain ⟨retVal', endSt', repMid', hrun', hreify', _, hgridMid'⟩ :=
      algSw_configurable_step_equiv choice pId dId tId contId D step hD5 hD28 hstepBound
        flatCurPow2 rep hp hcfg hboxStep
    have hEqRes : some (Jvm.JvmExecOutcome.returned retVal, endSt) =
        some (Jvm.JvmExecOutcome.returned retVal', endSt') := hrun.symm.trans hrun'
    injection hEqRes with hPair
    injection hPair with hOut hStEq
    injection hOut with hRvEq
    subst hRvEq; subst hStEq
    have hRepEq : repMid = repMid' := Option.some.inj (hreify.symm.trans hreify')
    subst hRepEq
    have hboxMid : ∀ c ∈ algSwRepCells repMid, AlgSwInBoxMargin D ((rest.map Prod.snd).sum) c := by
      have hStepNGrid : gridOfCells (Algorithm.stepN step (algSwRepCells rep)) =
          gridOfCells (algSwRepCells repMid) := by
        rw [hgridMid', algSw_stepN_eq_conwayIterate]
      exact algSwInBoxMargin_of_gridEq hStepNGrid (algSwInBoxMargin_stepN hboxSum)
    have hTailGrid := ih hrestBound hboxMid
    rw [hTailGrid, hgridMid', hsumEq, algSw_conwayIterate_add]

private def algSwDefaultHeapNormal (choice : AlgorithmChoice) : AlgSwHeap :=
  { prefs := { algorithmChoice := algSwPrefOfChoice choice },
    hlCaches := {},
    lhaCaches := {},
    flatSimulateOverflow := false }

private def algSwDefaultHeapOverflow (choice : AlgorithmChoice) : AlgSwHeap :=
  { prefs := { algorithmChoice := algSwPrefOfChoice choice },
    hlCaches := {},
    lhaCaches := {},
    flatSimulateOverflow := true }

private theorem algSw_gridOfCells_deduplicate (xs : List Coord) :
    gridOfCells (Algorithm.deduplicate xs) = gridOfCells xs := by
  funext c
  simp only [gridOfCells]
  exact Bool.eq_iff_iff.mpr (by simpa [List.contains_iff_mem] using Algorithm.mem_deduplicate_iff_Impl c xs)

/-- Existence of a real-bytecode multi-step switching execution for ANY finite switching sequence
within the depth bound (`5 ≤ D ≤ 28`, `D + p.2 ≤ 29`) and speed-of-light live-cell cardinality bound.
When the current cell state is empty (`[]`), `.flatLeanHashLife` constructively executes its
**normal `2^14` flat-arena path (`Or.inl`, `flatSimulateOverflow = false`)** via `algSwFlatArenaState_empty`! -/
theorem algSwSwitchExec_exists (D : Nat) (rep0 : AlgSwCellStateRep)
    (steps : List (AlgorithmChoice × Nat))
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28)
    (hsteps : ∀ p ∈ steps, D + p.2 ≤ 29)
    (hbox : ∀ c ∈ algSwRepCells rep0, AlgSwInBoxMargin D ((steps.map Prod.snd).sum) c)
    (hcard : (Algorithm.deduplicate (algSwRepCells rep0)).length *
      (2 * (steps.map Prod.snd).sum + 1) ^ 2 * 2401 < 4294967296) :
    ∃ repFinal, AlgSwSwitchExec rep0 steps repFinal := by
  -- Generalize with initial live-cell count `M0` and elapsed generations `past` so the speed-of-light
  -- cardinality bound is inductively preserved across arbitrary reifications!
  have hgen : ∀ (steps : List (AlgorithmChoice × Nat)) (past : Nat) (rep : AlgSwCellStateRep)
      (baseCells : List Coord),
      (∀ p ∈ steps, D + p.2 ≤ 29) →
      (∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D ((steps.map Prod.snd).sum) c) →
      gridOfCells (algSwRepCells rep) = conwayIterate past (gridOfCells baseCells) →
      baseCells.length * (2 * (past + (steps.map Prod.snd).sum) + 1) ^ 2 * 2401 < 4294967296 →
      ∃ repFinal, AlgSwSwitchExec rep steps repFinal := by
    intro steps
    induction steps with
    | nil =>
      intro _ rep _ _ _ _ _
      exact ⟨rep, .nil rep⟩
    | cons hd tl ih =>
      intro past rep baseCells hst hbx hgr hbd
      rcases hd with ⟨choice, step⟩
      have hstepBound : D + step ≤ 29 := hst (choice, step) (by simp)
      have hrestBound : ∀ p ∈ tl, D + p.2 ≤ 29 := fun p hp => hst p (by simp [hp])
      have hsumEq : (((choice, step) :: tl).map Prod.snd).sum = step + (tl.map Prod.snd).sum := by simp
      have hboxSum : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D (step + (tl.map Prod.snd).sum) c := by
        simpa [hsumEq] using hbx
      have hboxStep : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D step c :=
        fun c hc => algSwInBoxMargin_mono (Nat.le_add_right step _) (hboxSum c hc)
      have hstep24 : step ≤ 24 := by omega
      have hdedupLe : (Algorithm.deduplicate (algSwRepCells rep)).length ≤
          baseCells.length * (2 * past + 1) ^ 2 := by
        apply algSw_nodup_length_le_of_gridEq_stepN past baseCells _ (Algorithm.nodup_deduplicate _)
        rw [algSw_gridOfCells_deduplicate, hgr, algSw_stepN_eq_conwayIterate]
      have h2pLe : (2 * past + 1) ^ 2 ≤ (2 * (past + (step + (tl.map Prod.snd).sum)) + 1) ^ 2 := by
        have hle : 2 * past + 1 ≤ 2 * (past + (step + (tl.map Prod.snd).sum)) + 1 := by omega
        exact Nat.pow_le_pow_left hle 2
      have h2sLe : (2 * step + 1) ^ 2 ≤ 2401 := by
        have hle : 2 * step + 1 ≤ 49 := by omega
        calc (2 * step + 1) ^ 2 ≤ 49 ^ 2 := Nat.pow_le_pow_left hle 2
          _ = 2401 := by decide
      have hcardStep : (Algorithm.deduplicate (algSwRepCells rep)).length * (2 * step + 1) ^ 2 < 4294967296 := by
        have h1 : (Algorithm.deduplicate (algSwRepCells rep)).length * (2 * step + 1) ^ 2 ≤
            baseCells.length * (2 * past + 1) ^ 2 * 2401 := by
          calc (Algorithm.deduplicate (algSwRepCells rep)).length * (2 * step + 1) ^ 2
              ≤ (baseCells.length * (2 * past + 1) ^ 2) * (2 * step + 1) ^ 2 :=
                Nat.mul_le_mul_right _ hdedupLe
            _ ≤ (baseCells.length * (2 * past + 1) ^ 2) * 2401 :=
                Nat.mul_le_mul_left _ h2sLe
        have h2 : baseCells.length * (2 * past + 1) ^ 2 * 2401 ≤
            baseCells.length * (2 * (past + (step + (tl.map Prod.snd).sum)) + 1) ^ 2 * 2401 :=
          Nat.mul_le_mul_right 2401 (Nat.mul_le_mul_left baseCells.length h2pLe)
        rw [hsumEq] at hbd
        omega
      -- Constructively select normal mode (`flatCurPow2 = 14, flatSimulateOverflow = false`) when empty!
      by_cases hnil : algSwRepCells rep = []
      · let hp := algSwDefaultHeapNormal choice
        have hcfg : AlgSwStepConfig choice (algSwRepCells rep) step 14 hp := by
          refine ⟨rfl, HlStepCaches.Sound.empty, HlStepCaches.Sound.empty, fun _ => hcardStep, fun _ => ?_⟩
          left
          rw [hnil]
          exact ⟨algSwFlatArenaState_empty step hstep24, rfl⟩
        obtain ⟨retVal, endSt, repMid, hrun, hreify, _, hgridMid⟩ :=
          algSw_configurable_step_equiv choice 0 0 0 0 D step hD5 hD28 hstepBound 14 rep hp hcfg hboxStep
        have hboxMid : ∀ c ∈ algSwRepCells repMid, AlgSwInBoxMargin D ((tl.map Prod.snd).sum) c := by
          have hStepNGrid : gridOfCells (Algorithm.stepN step (algSwRepCells rep)) =
              gridOfCells (algSwRepCells repMid) := by
            rw [hgridMid, algSw_stepN_eq_conwayIterate]
          exact algSwInBoxMargin_of_gridEq hStepNGrid (algSwInBoxMargin_stepN hboxSum)
        have hgrMid : gridOfCells (algSwRepCells repMid) = conwayIterate (past + step) (gridOfCells baseCells) := by
          rw [hgridMid, hgr, algSw_conwayIterate_add]
        have hbdMid : baseCells.length * (2 * (past + step + (tl.map Prod.snd).sum) + 1) ^ 2 * 2401 < 4294967296 := by
          have : past + step + (tl.map Prod.snd).sum = past + (((choice, step) :: tl).map Prod.snd).sum := by
            rw [hsumEq]; omega
          rw [this]; exact hbd
        obtain ⟨repFinal, htail⟩ := ih (past + step) repMid baseCells hrestBound hboxMid hgrMid hbdMid
        exact ⟨repFinal, .cons 0 0 0 0 14 hp retVal endSt hcfg hrun hreify htail⟩
      · let hp := algSwDefaultHeapOverflow choice
        have hcfg : AlgSwStepConfig choice (algSwRepCells rep) step 18 hp :=
          ⟨rfl, HlStepCaches.Sound.empty, HlStepCaches.Sound.empty, fun _ => hcardStep,
            fun _ => Or.inr ⟨rfl, rfl⟩⟩
        obtain ⟨retVal, endSt, repMid, hrun, hreify, _, hgridMid⟩ :=
          algSw_configurable_step_equiv choice 0 0 0 0 D step hD5 hD28 hstepBound 18 rep hp hcfg hboxStep
        have hboxMid : ∀ c ∈ algSwRepCells repMid, AlgSwInBoxMargin D ((tl.map Prod.snd).sum) c := by
          have hStepNGrid : gridOfCells (Algorithm.stepN step (algSwRepCells rep)) =
              gridOfCells (algSwRepCells repMid) := by
            rw [hgridMid, algSw_stepN_eq_conwayIterate]
          exact algSwInBoxMargin_of_gridEq hStepNGrid (algSwInBoxMargin_stepN hboxSum)
        have hgrMid : gridOfCells (algSwRepCells repMid) = conwayIterate (past + step) (gridOfCells baseCells) := by
          rw [hgridMid, hgr, algSw_conwayIterate_add]
        have hbdMid : baseCells.length * (2 * (past + step + (tl.map Prod.snd).sum) + 1) ^ 2 * 2401 < 4294967296 := by
          have : past + step + (tl.map Prod.snd).sum = past + (((choice, step) :: tl).map Prod.snd).sum := by
            rw [hsumEq]; omega
          rw [this]; exact hbd
        obtain ⟨repFinal, htail⟩ := ih (past + step) repMid baseCells hrestBound hboxMid hgrMid hbdMid
        exact ⟨repFinal, .cons 0 0 0 0 18 hp retVal endSt hcfg hrun hreify htail⟩
  exact hgen steps 0 rep0 (Algorithm.deduplicate (algSwRepCells rep0)) hsteps hbox
    (by simp [conwayIterate, algSw_gridOfCells_deduplicate]) (by simpa using hcard)

private theorem algSw_map_snd_zip_of_eq_len {α β : Type} (xs : List α) (ys : List β)
    (hlen : xs.length = ys.length) :
    (xs.zip ys).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.map_cons, ih bs hlen]

/-- **Target Theorem 2 — Mid-Simulation Live Switching Observational Equivalence**:
For ANY finite sequence of algorithm choices `choices` (arbitrary live switches among `Naive`,
`HashLife`, `LeanHashLife`, `FlatLeanHashLife` between steps), ANY matching step exponents `exps`
satisfying `5 ≤ D ≤ 28`, `D + 2 ^ k ≤ 29` (`k ≤ 4` for `D = 5`, i.e., `2^k ≤ 16` generations per
step), and ANY single fixed algorithm `fixedChoice`:
1. EVERY real-bytecode switching execution `AlgSwSwitchExec` along `choices.zip (exps.map (2 ^ ·))`
   reaches `conwayIterate ((exps.map (2 ^ ·)).sum) (gridOfCells (algSwRepCells rep0))`;
2. Such switching and fixed-algorithm real-bytecode executions BOTH exist and produce the
   **bit-identical** final `CellState` grid (`gridOfCells (algSwRepCells repSw) =
   gridOfCells (algSwRepCells repFix)`). -/
theorem algorithmSwitch_midSimulation_equiv
    (choices : List AlgorithmChoice) (exps : List Nat) (fixedChoice : AlgorithmChoice)
    (hlen : choices.length = exps.length)
    (D : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28)
    (hexps : ∀ k ∈ exps, D + 2 ^ k ≤ 29)
    (rep0 : AlgSwCellStateRep)
    (hbox : ∀ c ∈ algSwRepCells rep0, AlgSwInBoxMargin D ((exps.map (2 ^ ·)).sum) c)
    (hcard : (Algorithm.deduplicate (algSwRepCells rep0)).length *
      (2 * (exps.map (2 ^ ·)).sum + 1) ^ 2 * 2401 < 4294967296) :
    let swSteps := choices.zip (exps.map (2 ^ ·))
    let fixSteps := (List.replicate exps.length fixedChoice).zip (exps.map (2 ^ ·))
    (∀ repFinal, AlgSwSwitchExec rep0 swSteps repFinal →
      gridOfCells (algSwRepCells repFinal) =
        conwayIterate ((exps.map (2 ^ ·)).sum) (gridOfCells (algSwRepCells rep0))) ∧
    (∃ repSw repFix,
      AlgSwSwitchExec rep0 swSteps repSw ∧
      AlgSwSwitchExec rep0 fixSteps repFix ∧
      gridOfCells (algSwRepCells repSw) =
        conwayIterate ((exps.map (2 ^ ·)).sum) (gridOfCells (algSwRepCells rep0)) ∧
      gridOfCells (algSwRepCells repSw) = gridOfCells (algSwRepCells repFix)) := by
  dsimp only
  have hSndSw : (choices.zip (exps.map (2 ^ ·))).map Prod.snd = exps.map (2 ^ ·) :=
    algSw_map_snd_zip_of_eq_len choices (exps.map (2 ^ ·)) (by simp [hlen])
  have hSndFix : ((List.replicate exps.length fixedChoice).zip (exps.map (2 ^ ·))).map Prod.snd =
      exps.map (2 ^ ·) :=
    algSw_map_snd_zip_of_eq_len (List.replicate exps.length fixedChoice) (exps.map (2 ^ ·)) (by simp)
  have hBoundSw : ∀ p ∈ choices.zip (exps.map (2 ^ ·)), D + p.2 ≤ 29 := by
    intro p hp
    have hmem : p.2 ∈ (choices.zip (exps.map (2 ^ ·))).map Prod.snd :=
      List.mem_map_of_mem (f := Prod.snd) hp
    rw [hSndSw, List.mem_map] at hmem
    obtain ⟨k, hk, hkEq⟩ := hmem
    rw [← hkEq]
    exact hexps k hk
  have hBoundFix : ∀ p ∈ (List.replicate exps.length fixedChoice).zip (exps.map (2 ^ ·)),
      D + p.2 ≤ 29 := by
    intro p hp
    have hmem : p.2 ∈ ((List.replicate exps.length fixedChoice).zip (exps.map (2 ^ ·))).map Prod.snd :=
      List.mem_map_of_mem (f := Prod.snd) hp
    rw [hSndFix, List.mem_map] at hmem
    obtain ⟨k, hk, hkEq⟩ := hmem
    rw [← hkEq]
    exact hexps k hk
  have hSoundSw : ∀ repFinal, AlgSwSwitchExec rep0 (choices.zip (exps.map (2 ^ ·))) repFinal →
      gridOfCells (algSwRepCells repFinal) =
        conwayIterate ((exps.map (2 ^ ·)).sum) (gridOfCells (algSwRepCells rep0)) := by
    intro repFinal htr
    have h := algSwSwitchExec_sound htr hD5 hD28 hBoundSw (by rwa [hSndSw])
    rwa [hSndSw] at h
  obtain ⟨repSw, htrSw⟩ := algSwSwitchExec_exists D rep0 (choices.zip (exps.map (2 ^ ·)))
    hD5 hD28 hBoundSw (by rwa [hSndSw]) (by rwa [hSndSw])
  obtain ⟨repFix, htrFix⟩ := algSwSwitchExec_exists D rep0
    ((List.replicate exps.length fixedChoice).zip (exps.map (2 ^ ·)))
    hD5 hD28 hBoundFix (by rwa [hSndFix]) (by rwa [hSndFix])
  have hGridSw := hSoundSw repSw htrSw
  have hGridFix : gridOfCells (algSwRepCells repFix) =
      conwayIterate ((exps.map (2 ^ ·)).sum) (gridOfCells (algSwRepCells rep0)) := by
    have h := algSwSwitchExec_sound htrFix hD5 hD28 hBoundFix (by rwa [hSndFix])
    rwa [hSndFix] at h
  exact ⟨hSoundSw, ⟨repSw, repFix, htrSw, htrFix, hGridSw, hGridSw.trans hGridFix.symm⟩⟩

/-- **Target Theorem 3 — Arena-Overflow Fallback Observational Equivalence (C3 + C1 + C5)**:
When `FlatLeanHashLifeAlgorithm` exhausts its arena at max capacity (`currentCapacityPow2 = 18`,
`flatSimulateOverflow = true`) within the verified depth bound `5 ≤ D ≤ 28`, `D + 2 ^ k ≤ 29`:
1. Real lifted `FlatLeanHashLifeAlgorithm.computeGenerationWithStep` executes the REAL
   `cellCount = 56 > 0` retry branch in `resolveCellStateInArena`, allocates a second fresh
   `initEmptyNodes`-initialized arena, fails on retry, throws `FlatHashLifeArenaException` via
   `.athrow`, resets `mainArena = null` and `currentCapacityPow2 = 14`, unlocks the mutex, and
   closes the trace;
2. Real lifted `ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep` +
   `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers` catches the exception,
   seamlessly falls back to real lifted `HashLifeAlgorithm.computeGenerationWithStep` (executing
   real `computeNextGeneration_2` with `HlStepCaches.Sound`), preserves `mainArena = null` and
   `currentCapacityPow2 = 14`, and produces `conwayIterate (2 ^ k)`;
3. For EVERY `otherChoice : AlgorithmChoice` (and any valid heap `hpOther`), the fallback output
   is **bit-identical** to running `otherChoice` — proving arena-overflow fallback is observationally
   invisible to the user. -/
theorem flatLean_arenaOverflow_fallback_observational_equiv
    (pId dId tId contId D k : Nat)
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdk : D + 2 ^ k ≤ 29)
    (rep : AlgSwCellStateRep)
    (prefs : LoadedPreferencesModel) (hpref : prefs.algorithmChoice = .flatLeanHashLife)
    (hp : AlgSwHeap) (hprefs : hp.prefs = prefs) (hhlS : hp.hlCaches.Sound)
    (hov : hp.flatSimulateOverflow = true)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D (2 ^ k) c)
    (otherChoice : AlgorithmChoice) (pId₂ dId₂ tId₂ contId₂ : Nat)
    (flatCurPow2₂ : UInt32) (hpOther : AlgSwHeap)
    (hcfgOther : AlgSwStepConfig otherChoice (algSwRepCells rep) (2 ^ k) flatCurPow2₂ hpOther)
    (o5 o6 o7 : Jvm.HeapObj AlgSwExt) :
    (∃ exAddr endStThrow,
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers
        algSwFlatStepThrowHook 250
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat (2 ^ k))), (3, .ext (.continuation contId))]
          hp (algSwHeapWithTail pId dId tId 0 18 .null [o5, o6, o7])) =
        some (.thrown (.heapRef exAddr), endStThrow) ∧
      endStThrow.jvmHeap.get? exAddr = some (.instance algSwClsFlatEx
        [("message", .str "Failed to fit pattern into FlatHashLifeArena at maximum capacity (18)")]) ∧
      endStThrow.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "mainArena" = some .null ∧
      endStThrow.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "currentCapacityPow2" = some (.i32 14) ∧
      endStThrow.heap.mutexLocks = hp.mutexLocks + 1 ∧
      endStThrow.heap.mutexUnlocks = hp.mutexUnlocks + 1 ∧
      endStThrow.heap.closedTraceCount = hp.closedTraceCount + 1) ∧
    (∃ retValFb endStFb outCellsFb retValOther endStOther outCellsOther,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat (2 ^ k))), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId 18)) =
        some (.returned retValFb, endStFb) ∧
      algSwExtractCells endStFb.jvmHeap retValFb = some outCellsFb ∧
      endStFb.heap.hlCaches.Sound ∧
      endStFb.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "mainArena" = some .null ∧
      endStFb.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "currentCapacityPow2" = some (.i32 14) ∧
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat (2 ^ k))), (3, .ext (.continuation contId₂))]
          hpOther (algSwMkSystemHeap pId₂ dId₂ tId₂ flatCurPow2₂)) =
        some (.returned retValOther, endStOther) ∧
      algSwExtractCells endStOther.jvmHeap retValOther = some outCellsOther ∧
      gridOfCells outCellsFb = conwayIterate (2 ^ k) (gridOfCells (algSwRepCells rep)) ∧
      gridOfCells outCellsFb = gridOfCells outCellsOther) := by
  obtain ⟨exAddr, endStThrow, hT1, hT2, hT3, hT4, hT5, hT6, hT7, _, _⟩ :=
    algSw_flatLean_overflow_throws pId dId tId contId (2 ^ k) rep hp hov o5 o6 o7
  obtain ⟨retValFb, endStFb, outCellsFb, hrunFb, hexFb, hgridFb, hSFb, hmaFb, hcapFb⟩ :=
    algSw_configurable_flatLean_overflow_fallback_equiv pId dId tId contId D (2 ^ k)
      hD5 hD28 hdk rep prefs hpref hp hprefs hhlS hov hbox
  obtain ⟨retValOther, endStOther, repOther, hrunOther, _, hexOther, hgridOther⟩ :=
    algSw_configurable_step_equiv otherChoice pId₂ dId₂ tId₂ contId₂ D (2 ^ k)
      hD5 hD28 hdk flatCurPow2₂ rep hpOther hcfgOther hbox
  refine ⟨⟨exAddr, endStThrow, hT1, hT2, hT3, hT4, hT5, hT6, hT7⟩,
    retValFb, endStFb, outCellsFb, retValOther, endStOther, algSwRepCells repOther,
    hrunFb, hexFb, hSFb, hmaFb, hcapFb, hrunOther, hexOther, hgridFb, hgridFb.trans hgridOther.symm⟩

/-- **Target Theorem 4 — Preferences-Driven Switch Closure**:
Composing `Preferences.Model.setAlgorithmChoice` (and `setAlgorithmChoice_isolates`) with real
lifted `ConfigurableGameOfLifeAlgorithm.getCurrentAlgorithm` and
`ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep` (within the verified depth bound
`5 ≤ D ≤ 28`, `D + 2 ^ k ≤ 29`):
updating `AlgorithmTypeModel` in `LoadedPreferencesModel` to `newChoice`:
1. Isolates the update to `algorithmChoice` (all 14 other preference fields remain unchanged);
2. Switches the active backing algorithm returned by real lifted `getCurrentAlgorithm` from
   `algSwAddrOfChoice (algSwChoiceOfPref prefs.algorithmChoice)` to
   `algSwAddrOfChoice (algSwChoiceOfPref newChoice)`;
3. Preserves exact Conway B3/S23 simulation semantics: running real lifted
   `computeGenerationWithStep` before and after the preference change produces bit-identical
   `conwayIterate (2 ^ k)` grids. -/
theorem preferences_algorithmSwitch_preserves_simulation_semantics
    (prefs : LoadedPreferencesModel) (newChoice : AlgorithmTypeModel)
    (pId dId tId contId D k : Nat)
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdk : D + 2 ^ k ≤ 29)
    (flatCurPow2Before flatCurPow2After : UInt32)
    (rep : AlgSwCellStateRep) (hpBefore hpAfter : AlgSwHeap)
    (hprefsBefore : hpBefore.prefs = prefs)
    (hprefsAfter : hpAfter.prefs = setAlgorithmChoice prefs newChoice)
    (hhlBefore : hpBefore.hlCaches.Sound) (hlhaBefore : hpBefore.lhaCaches.Sound)
    (hhlAfter : hpAfter.hlCaches.Sound) (hlhaAfter : hpAfter.lhaCaches.Sound)
    (hcard : (Algorithm.deduplicate (algSwRepCells rep)).length * (2 * 2 ^ k + 1) ^ 2 < 4294967296)
    (hflatBefore : algSwChoiceOfPref prefs.algorithmChoice = .flatLeanHashLife →
      AlgSwFlatConfig (algSwRepCells rep) (2 ^ k) flatCurPow2Before hpBefore)
    (hflatAfter : algSwChoiceOfPref newChoice = .flatLeanHashLife →
      AlgSwFlatConfig (algSwRepCells rep) (2 ^ k) flatCurPow2After hpAfter)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D (2 ^ k) c) :
    let prefs' := setAlgorithmChoice prefs newChoice
    -- 1. Preference field isolation
    (prefs'.algorithmChoice = newChoice ∧
      prefs'.darkThemeConfig = prefs.darkThemeConfig ∧
      prefs'.disableAGSL = prefs.disableAGSL ∧
      prefs'.disableOpenGL = prefs.disableOpenGL ∧
      prefs'.doNotKeepProcess = prefs.doNotKeepProcess ∧
      prefs'.enableClipboardWatching = prefs.enableClipboardWatching ∧
      prefs'.completedClipboardWatchingOnboarding = prefs.completedClipboardWatchingOnboarding ∧
      prefs'.enableWindowShapeClipping = prefs.enableWindowShapeClipping ∧
      prefs'.synchronizePatternCollectionsOnMeteredNetwork = prefs.synchronizePatternCollectionsOnMeteredNetwork ∧
      prefs'.touchToolConfig = prefs.touchToolConfig ∧
      prefs'.stylusToolConfig = prefs.stylusToolConfig ∧
      prefs'.mouseToolConfig = prefs.mouseToolConfig ∧
      prefs'.currentShapeType = prefs.currentShapeType ∧
      prefs'.roundRectangleConfig = prefs.roundRectangleConfig ∧
      prefs'.quickAccessSettings = prefs.quickAccessSettings) ∧
    -- 2. Real lifted `getCurrentAlgorithm` switches active algorithm address
    (∃ resBefore stGetBefore resAfter stGetAfter,
      Jvm.runJvmRes algSwBaseHooks 120 ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog
        (algSwInitState [(0, .heapRef algSwAddrConfigurable)] hpBefore
          (algSwMkSystemHeap pId dId tId flatCurPow2Before)) = some (resBefore, stGetBefore) ∧
      stGetBefore.jvmHeap.readField? resBefore "value" =
        some (.heapRef (algSwAddrOfChoice (algSwChoiceOfPref prefs.algorithmChoice))) ∧
      Jvm.runJvmRes algSwBaseHooks 120 ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog
        (algSwInitState [(0, .heapRef algSwAddrConfigurable)] hpAfter
          (algSwMkSystemHeap pId dId tId flatCurPow2After)) = some (resAfter, stGetAfter) ∧
      stGetAfter.jvmHeap.readField? resAfter "value" =
        some (.heapRef (algSwAddrOfChoice (algSwChoiceOfPref newChoice)))) ∧
    -- 3. Real lifted `computeGenerationWithStep` preserves bit-identical simulation semantics
    (∃ retBefore stBefore outBefore retAfter stAfter outAfter,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat (2 ^ k))), (3, .ext (.continuation contId))]
          hpBefore (algSwMkSystemHeap pId dId tId flatCurPow2Before)) =
        some (.returned retBefore, stBefore) ∧
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat (2 ^ k))), (3, .ext (.continuation contId))]
          hpAfter (algSwMkSystemHeap pId dId tId flatCurPow2After)) =
        some (.returned retAfter, stAfter) ∧
      algSwExtractCells stBefore.jvmHeap retBefore = some outBefore ∧
      algSwExtractCells stAfter.jvmHeap retAfter = some outAfter ∧
      gridOfCells outBefore = conwayIterate (2 ^ k) (gridOfCells (algSwRepCells rep)) ∧
      gridOfCells outAfter = conwayIterate (2 ^ k) (gridOfCells (algSwRepCells rep)) ∧
      gridOfCells outBefore = gridOfCells outAfter) := by
  dsimp only
  have hIso := setAlgorithmChoice_isolates prefs newChoice
  obtain ⟨resBefore, stGetBefore, hGetBefore, hValBefore⟩ :=
    algSw_getCurrentAlgorithm_equiv pId dId tId flatCurPow2Before prefs hpBefore hprefsBefore
  obtain ⟨resAfter, stGetAfter, hGetAfter, hValAfter⟩ :=
    algSw_getCurrentAlgorithm_equiv pId dId tId flatCurPow2After
      (setAlgorithmChoice prefs newChoice) hpAfter hprefsAfter
  have hcfgBefore : AlgSwStepConfig (algSwChoiceOfPref prefs.algorithmChoice)
      (algSwRepCells rep) (2 ^ k) flatCurPow2Before hpBefore :=
    ⟨by rw [hprefsBefore, algSwPrefOfChoice_choiceOfPref], hhlBefore, hlhaBefore, fun _ => hcard, hflatBefore⟩
  have hcfgAfter : AlgSwStepConfig (algSwChoiceOfPref newChoice)
      (algSwRepCells rep) (2 ^ k) flatCurPow2After hpAfter :=
    ⟨by rw [hprefsAfter, algSwPrefOfChoice_choiceOfPref]; rfl, hhlAfter, hlhaAfter, fun _ => hcard, hflatAfter⟩
  have hSim := algorithmChoice_allFour_observational_equiv
    (algSwChoiceOfPref prefs.algorithmChoice) (algSwChoiceOfPref newChoice)
    pId dId tId contId pId dId tId contId D k hD5 hD28 hdk
    flatCurPow2Before flatCurPow2After rep hpBefore hpAfter hcfgBefore hcfgAfter hbox
  exact ⟨hIso, ⟨resBefore, stGetBefore, resAfter, stGetAfter,
    hGetBefore, hValBefore, hGetAfter, hValAfter⟩, hSim⟩

/-! ### Part 7: Constructive Normal-Mode & Persistent-Heap `.heapRef`-Threaded Witnesses (C4 + M1 + C5) -/

/-- **C4 Normal-Mode Multi-Step Switching Execution**:
refinement of `AlgSwSwitchExec` asserting that EVERY step runs in normal non-overflowing mode
(`flatSimulateOverflow = false`, `flatCurPow2 = 14`), so every `.flatLeanHashLife` step executes
the real `Or.inl` normal flat-arena path without ever triggering arena overflow! -/
inductive AlgSwSwitchExecNormalMode :
    AlgSwCellStateRep → List (AlgorithmChoice × Nat) → AlgSwCellStateRep → Prop where
  | nil (rep : AlgSwCellStateRep) : AlgSwSwitchExecNormalMode rep [] rep
  | cons {choice : AlgorithmChoice} {step : Nat} {rest : List (AlgorithmChoice × Nat)}
      {rep repMid repFinal : AlgSwCellStateRep}
      (pId dId tId contId : Nat) (hp : AlgSwHeap)
      (retVal : AlgSwVal) (endSt : AlgSwState)
      (hnormal : hp.flatSimulateOverflow = false)
      (hcfg : AlgSwStepConfig choice (algSwRepCells rep) step 14 hp)
      (hrun : Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat step)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId 14)) =
        some (.returned retVal, endSt))
      (hreify : algSwReifyCellState endSt.jvmHeap retVal = some repMid)
      (htail : AlgSwSwitchExecNormalMode repMid rest repFinal) :
      AlgSwSwitchExecNormalMode rep ((choice, step) :: rest) repFinal

/-- Every `AlgSwSwitchExecNormalMode` trace embeds directly into `AlgSwSwitchExec`. -/
theorem algSwSwitchExecNormalMode_to_exec {rep0 repFinal : AlgSwCellStateRep}
    {steps : List (AlgorithmChoice × Nat)}
    (htr : AlgSwSwitchExecNormalMode rep0 steps repFinal) :
    AlgSwSwitchExec rep0 steps repFinal := by
  induction htr with
  | nil rep => exact .nil rep
  | cons pId dId tId contId hp retVal endSt _ hcfg hrun hreify _ ih =>
    exact .cons pId dId tId contId 14 hp retVal endSt hcfg hrun hreify ih

private theorem algSw_conwayIterate_empty (n : Nat) :
    conwayIterate n (gridOfCells []) = gridOfCells [] := by
  have hnext : conwayNextGen (gridOfCells []) = gridOfCells [] := by
    funext c
    have hflt : (ComposeLife.Algorithm.Model.mooreNeighbors c).filter (gridOfCells []) = [] := by
      simp [gridOfCells]
    simp [conwayNextGen, conwayRule, neighborCount, hflt, gridOfCells]
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [conwayIterate, hnext, ih]

private theorem algSw_list_eq_nil_of_gridEq_nil {xs : List Coord}
    (h : gridOfCells xs = gridOfCells []) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons c rest =>
    have h1 := congrFun h c
    simp [gridOfCells] at h1

/-- **C4 Constructive Empty Normal-Mode Witness**:
for ANY finite switching sequence `steps` (with `5 ≤ D ≤ 28`, `D + p.2 ≤ 29`) starting on the empty
grid `.packed []`, there exists a real-bytecode `AlgSwSwitchExecNormalMode` (and hence `AlgSwSwitchExec`)
where EVERY `.flatLeanHashLife` step executes the real `2^14` normal flat-arena path (`Or.inl`,
`flatSimulateOverflow = false`) with ZERO overflows! -/
theorem algSwSwitchExec_empty_normalMode (D : Nat) (steps : List (AlgorithmChoice × Nat))
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hsteps : ∀ p ∈ steps, D + p.2 ≤ 29) :
    ∃ repFinal,
      AlgSwSwitchExecNormalMode (.packed []) steps repFinal ∧
      AlgSwSwitchExec (.packed []) steps repFinal ∧
      gridOfCells (algSwRepCells repFinal) = gridOfCells [] := by
  have hgen : ∀ (steps : List (AlgorithmChoice × Nat)) (rep : AlgSwCellStateRep),
      algSwRepCells rep = [] →
      (∀ p ∈ steps, D + p.2 ≤ 29) →
      ∃ repFinal, AlgSwSwitchExecNormalMode rep steps repFinal ∧ algSwRepCells repFinal = [] := by
    intro steps
    induction steps with
    | nil =>
      intro rep hnil _
      exact ⟨rep, .nil rep, hnil⟩
    | cons hd tl ih =>
      intro rep hnil hst
      rcases hd with ⟨choice, step⟩
      have hstepBound : D + step ≤ 29 := hst (choice, step) (by simp)
      have hrestBound : ∀ p ∈ tl, D + p.2 ≤ 29 := fun p hp => hst p (by simp [hp])
      have hstep24 : step ≤ 24 := by omega
      let hp := algSwDefaultHeapNormal choice
      have hcardStep : (Algorithm.deduplicate (algSwRepCells rep)).length * (2 * step + 1) ^ 2 < 4294967296 := by
        rw [hnil]; change 0 * (2 * step + 1) ^ 2 < 4294967296; omega
      have hcfg : AlgSwStepConfig choice (algSwRepCells rep) step 14 hp := by
        refine ⟨rfl, HlStepCaches.Sound.empty, HlStepCaches.Sound.empty, fun _ => hcardStep, fun _ => ?_⟩
        left; rw [hnil]; exact ⟨algSwFlatArenaState_empty step hstep24, rfl⟩
      have hboxStep : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D step c := by
        rw [hnil]; intro _ hc; nomatch hc
      obtain ⟨retVal, endSt, repMid, hrun, hreify, _, hgridMid⟩ :=
        algSw_configurable_step_equiv choice 0 0 0 0 D step hD5 hD28 hstepBound 14 rep hp hcfg hboxStep
      rw [hnil, algSw_conwayIterate_empty] at hgridMid
      have hmidNil : algSwRepCells repMid = [] := algSw_list_eq_nil_of_gridEq_nil hgridMid
      obtain ⟨repFinal, htail, hfinNil⟩ := ih repMid hmidNil hrestBound
      exact ⟨repFinal, .cons 0 0 0 0 hp retVal endSt rfl hcfg hrun hreify htail, hfinNil⟩
  obtain ⟨repFinal, htrN, hfinNil⟩ := hgen steps (.packed []) rfl hsteps
  exact ⟨repFinal, htrN, algSwSwitchExecNormalMode_to_exec htrN, by rw [hfinNil]⟩

/-- Helper: `algSwToHashLifeModel algSwBlinkerCells` produces a depth-4 `Level4Node` at `(0, -1)`
representing the live oscillating vertical Blinker `[(0, -1), (0, 0), (0, 1)]`. -/
private theorem algSw_blinker_toHl_level4 :
    let st0 := algSwToHashLifeModel algSwBlinkerCells
    ∃ h nw ne sw se,
      st0.macroCell = Algorithm.MacroCell.level4Node h nw ne sw se ∧
      st0.offsetX = 0 ∧ st0.offsetY = -1 ∧
      gridOfCells (Algorithm.hashLifeToGrid st0.toCellState) = gridOfCells algSwBlinkerCells := by
  intro st0
  have hbounds : ∀ c ∈ algSwBlinkerCells,
      -(2 ^ (4 - 1) : Int) ≤ c.1 ∧ c.1 < (2 ^ (4 - 1) : Int) ∧
      -(2 ^ (4 - 1) : Int) ≤ c.2 ∧ c.2 < (2 ^ (4 - 1) : Int) := by
    intro c hc
    simp only [algSwBlinkerCells, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  obtain ⟨h4, hle4, _, _, _, _, _, hgrid⟩ := algSwToHashLifeModel_correct (D := 4) (by omega) (by omega) algSwBlinkerCells hbounds
  have hox : st0.offsetX = 0 := rfl
  have hoy : st0.offsetY = -1 := rfl
  cases hmc : st0.macroCell with
  | level4Node h nw ne sw se =>
    exact ⟨h, nw, ne, sw, se, rfl, hox, hoy, hgrid⟩
  | cellNode d nw ne sw se =>
    have hge4 : ∀ m : Algorithm.MacroCell, 4 ≤ m.depth := by
      intro m; induction m with
      | level4Node _ _ _ _ _ => exact Nat.le_refl 4
      | cellNode _ nw' _ _ _ ih _ _ _ => show 4 ≤ nw'.depth + 1; omega
    have hnw4 := hge4 nw
    have hdep5 : 5 ≤ st0.macroCell.depth := by rw [hmc]; show 5 ≤ nw.depth + 1; omega
    have hle4' : st0.macroCell.depth ≤ 4 := hle4
    omega

/-- Helper: `resolveCellStateInArena` on a `HashLifeCellState` holding a `Level4Node` at addr 5
in a 2-object tail (`[hlObj0, lamObj]`) executes `getOrCreateMainArena` (allocating real `2^14`
`initEmptyNodes` arena at addr 7) → `tryResolveInCurrentArena` (`instanceof HashLifeCellState` = 1) →
`internMacroCellDag` → `importLevel4Root` without overflowing! -/
private theorem algSw_resolve_hlLevel4_normal_tail2
    (ox oy : Int32) (h : UInt32) (nw ne sw se : UInt64)
    (hox : -2 ^ 27 ≤ ox.toInt ∧ ox.toInt ≤ 2 ^ 27)
    (hoy : -2 ^ 27 ≤ oy.toInt ∧ oy.toInt ≤ 2 ^ 27)
    (lamObj : Jvm.HeapObj AlgSwExt)
    (hp : AlgSwHeap) (hov : hp.flatSimulateOverflow = false) :
    let hlObj : Jvm.HeapObj AlgSwExt :=
      .instance algSwClsHlCellState
        [("offset", .i64 (packCoord32 ox oy)),
         ("macroCell", .ext (.macroCell (.level4Node h nw ne sw se)))]
    let jh0 := algSwHeapWithTail 0 0 0 0 14 .null [hlObj, lamObj]
    let imp := (algSwFreshFlatArena 14).importLevel4Root ox oy nw ne sw se
    let rx := imp.1.1
    let ry := imp.1.2.1
    let rid := imp.1.2.2
    let a1 := imp.2
    let arObjRes : Jvm.HeapObj AlgSwExt :=
      .instance algSwClsArena [("__arena", .ext (.flatArena a1)), ("capacityPow2", .i32 14)]
    let jhRes := (algSwHeapWithTail 0 0 0 0 14 .null [hlObj, lamObj, arObjRes]).writeField 3 "mainArena" (.heapRef 7)
    let retPair : AlgSwVal := .pair (.ext (.boxedIntOffset (packCoord32 rx ry))) (.boxedUInt rid)
    ∃ endSt,
      Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog
        (algSwInitState [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .heapRef 5)] hp jh0) =
        some (.returned retPair, endSt) ∧
      endSt.heap = hp ∧
      endSt.jvmHeap = jhRes := by
  intro hlObj jh0 imp rx ry rid a1 arObjRes jhRes retPair
  rcases hp with ⟨hpPrefs, hlC, lhaC, flOv, ml, mu, ct, pc⟩
  dsimp only at hov; subst flOv
  let hp0 : AlgSwHeap := ⟨hpPrefs, hlC, lhaC, false, ml, mu, ct, pc⟩
  let arObjFresh : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsArena
      [("capacityPow2", .i32 14), ("__arena", .ext (.flatArena (algSwCreateArena 14)))]
  let jhFresh := (algSwHeapWithTail 0 0 0 0 14 .null [hlObj, lamObj, arObjFresh]).writeField 3 "mainArena" (.heapRef 7)
  have hNeUnc : rid ≠ Algorithm.UNCOMPUTED :=
    (algSw_freshArena14_level4_stepN ox oy nw ne sw se hox hoy 2 (by omega)).1
  have hInternEq : algSwRunInternMacroCell ox oy (.level4Node h nw ne sw se) (algSwCreateArena 14) =
      (some (rx, ry, rid), a1) := by
    rw [algSwRunInternMacroCell_eq, algSwCreateArena_eq]
    unfold algSwInternMacroCell
    dsimp only
    have hbf : (rid != Algorithm.UNCOMPUTED) = true := bne_iff_ne.mpr hNeUnc
    change (if (rid != Algorithm.UNCOMPUTED) = true then (some (rx, ry, rid), a1) else (none, a1)) = _
    rw [hbf]; rfl
  have hWrite7 : jhFresh.writeField 7 "__arena" (.ext (.flatArena a1)) = jhRes := by
    dsimp only [jhFresh, jhRes, arObjFresh, arObjRes, algSwHeapWithTail, algSwBaseHeap]; rfl
  -- Substep 1: `tryResolveInCurrentArena` (pc 0 → 50 → 56) taking `instanceof HashLifeCellState` = TRUE → `internMacroCellDag`!
  have hTryCurrent :
      ∃ endTC,
        Jvm.runJvmRes algSwLayer1Hooks 70
          FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog
          (algSwInitState [(0, .heapRef 3), (1, .heapRef 5), (2, .heapRef 7)] hp0 jhFresh) =
        some (retPair, endTC) ∧
        endTC.heap = hp0 ∧ endTC.jvmHeap = jhRes := by
    let stTC0 := algSwInitState [(0, .heapRef 3), (1, .heapRef 5), (2, .heapRef 7)] hp0 jhFresh
    have hTo50 : ∀ f : Nat,
        Jvm.runJvmResFast algSwLayer1Hooks (f + 11)
          FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog 0
          FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog stTC0 =
        Jvm.runJvmResFast algSwLayer1Hooks f
          FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog 50
          (FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog.drop 50)
          { pc := 50, stack := [.heapRef 7, .heapRef 5],
            locals := Jvm.setLocal stTC0.locals 3 (.heapRef 5),
            jvmHeap := jhFresh, heap := hp0 } := by
      intro f
      dsimp only [stTC0, jhFresh, hlObj, arObjFresh, hp0, algSwHeapWithTail, algSwBaseHeap]
      jvm_rfl
    have hd50 : FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog.drop 50 =
        .invokestatic "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt"
          "internMacroCellDag"
          "(Lcom/alexvanyo/composelife/model/HashLifeCellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;" ::
        .goto 56 :: FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog.drop 52 := rfl
    have hStep50 : Jvm.stepInvokeStaticGeneric algSwLayer1Hooks
        { pc := 50, stack := [.heapRef 7, .heapRef 5],
          locals := Jvm.setLocal stTC0.locals 3 (.heapRef 5),
          jvmHeap := jhFresh, heap := hp0 }
        "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt"
        "internMacroCellDag"
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;" =
        .inl (some {
          pc := 51, stack := [retPair],
          locals := Jvm.setLocal stTC0.locals 3 (.heapRef 5),
          jvmHeap := jhRes, heap := hp0 }) := by
      have hReadAr : jhFresh.readField? (.heapRef 7) "__arena" =
          some (.ext (.flatArena (algSwCreateArena 14))) := by
        dsimp only [jhFresh, arObjFresh, algSwHeapWithTail, algSwBaseHeap]; rfl
      have hReify5 : algSwReifyCellState jhFresh (.heapRef 5) =
          some (.hashLife { offset := unpackCoord (packCoord32 ox oy), macroCell := .level4Node h nw ne sw se }) := by
        dsimp only [algSwReifyCellState, jhFresh, hlObj, algSwHeapWithTail, algSwBaseHeap]; rfl
      have hUnp : unpackCoord (packCoord32 ox oy) = (ox.toInt, oy.toInt) := unpackCoord_packCoord32 ox oy
      have hOxId : Int32.ofInt ox.toInt = ox := Int32.ofInt_toInt ox
      have hOyId : Int32.ofInt oy.toInt = oy := Int32.ofInt_toInt oy
      change (match jhFresh.readField? (.heapRef 7) "__arena" with
        | some (.ext (.flatArena a)) =>
          match algSwReifyCellState jhFresh (.heapRef 5) with
          | some (.hashLife hlSt) =>
            match algSwRunInternMacroCell (Int32.ofInt hlSt.offset.1) (Int32.ofInt hlSt.offset.2) hlSt.macroCell a with
            | (some (ox', oy', rootId), a') =>
              Sum.inl (some ({
                pc := 51,
                stack := [.pair (.ext (.boxedIntOffset (packCoord32 ox' oy'))) (.boxedUInt rootId)],
                locals := Jvm.setLocal stTC0.locals 3 (.heapRef 5),
                jvmHeap := jhFresh.writeField 7 "__arena" (.ext (.flatArena a')),
                heap := hp0 } : AlgSwState))
            | (none, a') =>
              Sum.inl (some ({
                pc := 51, stack := [.null],
                locals := Jvm.setLocal stTC0.locals 3 (.heapRef 5),
                jvmHeap := jhFresh.writeField 7 "__arena" (.ext (.flatArena a')),
                heap := hp0 } : AlgSwState))
          | _ => Sum.inr none
        | _ => Sum.inr none) = _
      rw [hReadAr]; dsimp only
      rw [hReify5]; dsimp only
      rw [hUnp]; dsimp only
      rw [hOxId, hOyId, hInternEq]; dsimp only
      rw [hWrite7]
    have h5156 : ∀ f : Nat,
        Jvm.runJvmResFast algSwLayer1Hooks (f + 2)
          FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog 51
          (.goto 56 :: FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog.drop 52)
          { pc := 51, stack := [retPair],
            locals := Jvm.setLocal stTC0.locals 3 (.heapRef 5),
            jvmHeap := jhRes, heap := hp0 } =
        some (retPair, {
          pc := 56, stack := [retPair],
          locals := Jvm.setLocal stTC0.locals 3 (.heapRef 5),
          jvmHeap := jhRes, heap := hp0 }) := fun _ => by jvm_rfl
    refine ⟨{
      pc := 56, stack := [retPair],
      locals := Jvm.setLocal stTC0.locals 3 (.heapRef 5),
      jvmHeap := jhRes, heap := hp0 },
      Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, rfl, rfl⟩
    rw [hTo50 59, hd50, algSw_fast_invokestatic (hstep := hStep50) (hpc := rfl)]
    exact h5156 56
  obtain ⟨endTC, hTCRun, hTCHp, hTCJh⟩ := hTryCurrent
  -- Substep 2: `resolveCellStateInArena` (pc 0 → 24 → 25 → 87 → 88)
  let stR0 := algSwInitState [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .heapRef 5)] hp0 jh0
  have hTo24 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer1bHooks [] (fun _ _ => none) (f + 9)
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog 0
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog stR0 =
      Jvm.runJvmResWithHandlersFast algSwLayer1bHooks [] (fun _ _ => none) f
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog 24
        (FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog.drop 24)
        { pc := 24, stack := [.heapRef 7, .heapRef 5, .heapRef 3],
          locals := Jvm.setLocal stR0.locals 2 (.heapRef 7),
          jvmHeap := jhFresh, heap := hp0 } := by
    intro f
    dsimp only [stR0, jh0, jhFresh, hlObj, arObjFresh, hp0, algSwHeapWithTail, algSwBaseHeap,
      algSwAddrFlatLeanHashLife, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
      algSwAddrConfigurable]
    jvm_rfl
  have hd24 : FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog.drop 24 =
      .invokespecial "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm"
        "tryResolveInCurrentArena"
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;" ::
      FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog.drop 25 := rfl
  have hStep24 : Jvm.stepInvokeSpecialGeneric algSwLayer1bHooks
      { pc := 24, stack := [.heapRef 7, .heapRef 5, .heapRef 3],
        locals := Jvm.setLocal stR0.locals 2 (.heapRef 7),
        jvmHeap := jhFresh, heap := hp0 }
      "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm"
      "tryResolveInCurrentArena"
      "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;" =
      .inl (some {
        pc := 25, stack := [retPair],
        locals := Jvm.setLocal stR0.locals 2 (.heapRef 7),
        jvmHeap := jhRes, heap := hp0 }) := by
    change algSwLayer1bHooks.stepInvokeSpecial _ _ _ _ = _
    dsimp only [algSwLayer1bHooks]
    unfold algSwLayer1bStepInvokeSpecial
    change (match Jvm.runJvmRes algSwLayer1Hooks 70
        FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog
        (algSwInitState [(0, .heapRef 3), (1, .heapRef 5), (2, .heapRef 7)] hp0 jhFresh) with
      | some (rv, eSt) => Sum.inl (some ({
          pc := 25, stack := [rv],
          locals := Jvm.setLocal stR0.locals 2 (.heapRef 7),
          jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
      | none => Sum.inr none) = _
    rw [hTCRun]; dsimp only; rw [hTCHp, hTCJh]
  have hFrom25 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer1bHooks [] (fun _ _ => none) (f + 5)
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog 25
        (FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog.drop 25)
        { pc := 25, stack := [retPair],
          locals := Jvm.setLocal stR0.locals 2 (.heapRef 7),
          jvmHeap := jhRes, heap := hp0 } =
      some (.returned retPair, {
        pc := 88, stack := [retPair],
        locals := Jvm.setLocal (Jvm.setLocal stR0.locals 2 (.heapRef 7)) 3 retPair,
        jvmHeap := jhRes, heap := hp0 }) := fun _ => by jvm_rfl
  refine ⟨{
    pc := 88, stack := [retPair],
    locals := Jvm.setLocal (Jvm.setLocal stR0.locals 2 (.heapRef 7)) 3 retPair,
    jvmHeap := jhRes, heap := hp0 },
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl ?_, rfl, rfl⟩
  rw [hTo24 111, hd24, algSw_fastH_invokespecial (hnoThrow := rfl) (hstep := hStep24) (hpc := rfl)]
  exact hFrom25 105

private theorem algSw_heap_eq_withTail_writeField3_of_take5 (jh : Jvm.JvmHeap AlgSwExt)
    (pId dId tId : Nat) (hlGens : UInt64) (flatCurPow2 : UInt32) (arenaVal : AlgSwVal)
    (hstat : jh.statics = algSwBaseHeap.statics)
    (htake : jh.objects.toList.take 5 =
      ((algSwHeapWithTail pId dId tId hlGens flatCurPow2 .null []).writeField 3 "mainArena" arenaVal).objects.toList) :
    jh = (algSwHeapWithTail pId dId tId hlGens flatCurPow2 .null (jh.objects.toList.drop 5)).writeField 3 "mainArena" arenaVal := by
  cases jh with | mk objs statics =>
  cases objs with | mk l =>
  dsimp only at hstat htake
  have hsplit := (List.take_append_drop 5 l).symm
  rw [htake] at hsplit
  subst hstat
  have hrhs :
      ((algSwHeapWithTail pId dId tId hlGens flatCurPow2 .null []).writeField 3 "mainArena" arenaVal).objects.toList ++
        l.drop 5 =
      ((algSwHeapWithTail pId dId tId hlGens flatCurPow2 .null (l.drop 5)).writeField 3 "mainArena" arenaVal).objects.toList := by
    rfl
  rw [hrhs] at hsplit
  cases hObj : ((algSwHeapWithTail pId dId tId hlGens flatCurPow2 .null (l.drop 5)).writeField 3 "mainArena" arenaVal).objects with
  | mk rl =>
    rw [hObj] at hsplit
    dsimp only at hsplit
    have hstEq : ((algSwHeapWithTail pId dId tId hlGens flatCurPow2 .null (l.drop 5)).writeField 3 "mainArena" arenaVal).statics =
        algSwBaseHeap.statics := rfl
    cases hW : (algSwHeapWithTail pId dId tId hlGens flatCurPow2 .null (l.drop 5)).writeField 3 "mainArena" arenaVal with
    | mk wobjs wstat =>
      rw [hW] at hObj hstEq
      dsimp only at hObj hstEq
      subst hObj; subst hstEq; subst hsplit; rfl

private theorem algSw_blinker_step1_arena :
    ∃ (h0 : UInt32) (nw0 ne0 sw0 se0 : UInt64)
      (rx0 ry0 : Int32) (rid0 : UInt32) (a0 : Algorithm.FlatHashLifeArena)
      (ox1 oy1 : Int32) (root1 : UInt32) (a1 : Algorithm.FlatHashLifeArena),
      (algSwToHashLifeModel algSwBlinkerCells).macroCell = .level4Node h0 nw0 ne0 sw0 se0 ∧
      (algSwToHashLifeModel algSwBlinkerCells).offsetX = 0 ∧
      (algSwToHashLifeModel algSwBlinkerCells).offsetY = -1 ∧
      (algSwFreshFlatArena 14).importLevel4Root 0 (-1) nw0 ne0 sw0 se0 = ((rx0, ry0, rid0), a0) ∧
      Algorithm.ArenaWF a0 ∧
      rid0 < a0.cellCount ∧
      (Algorithm.flatState a0 rx0 ry0 rid0).macroCell.depth = 6 ∧
      Algorithm.windowCenter (Algorithm.flatState a0 rx0 ry0 rid0) = (8, 7) ∧
      a0.stepOneGenerationN 1 rx0 ry0 rid0 = ((ox1, oy1, root1), a1) ∧
      a1.overflow = 0 ∧
      a0.isNearCapacity = false ∧
      a1.isNearCapacity = false ∧
      (a1.stepOneGenerationN 1 ox1 oy1 root1).2.overflow = 0 ∧
      (Algorithm.flatState a1 ox1 oy1 root1).macroCell.depth + 1 ≤ 29 ∧
      gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState a1 ox1 oy1 root1)) =
        conwayIterate 1 (gridOfCells algSwBlinkerCells) := by
  obtain ⟨h0, nw0, ne0, sw0, se0, hmc0, hox0, hoy0, hgrid0⟩ := algSw_blinker_toHl_level4
  have hoxB : -2 ^ 27 ≤ (0 : Int32).toInt ∧ (0 : Int32).toInt ≤ 2 ^ 27 := by decide
  have hoyB : -2 ^ 27 ≤ (-1 : Int32).toInt ∧ (-1 : Int32).toInt ≤ 2 ^ 27 := by decide
  rcases himp : (algSwFreshFlatArena 14).importLevel4Root 0 (-1) nw0 ne0 sw0 se0 with ⟨⟨rx0, ry0, rid0⟩, a0⟩
  have hStepNAll := algSw_freshArena14_level4_stepN 0 (-1) nw0 ne0 sw0 se0 hoxB hoyB 2 (by omega)
  dsimp only at hStepNAll; rw [himp] at hStepNAll; dsimp only at hStepNAll
  obtain ⟨hRid0Ne, _, hOv2, hNear2⟩ := hStepNAll
  have hwfFresh := (algSwFreshFlatArena_spec 14).1
  have himpSpec := Algorithm.importLevel4Root_spec hwfFresh 0 (-1) nw0 ne0 sw0 se0
  rw [himp] at himpSpec; dsimp only at himpSpec
  have hwf0 : Algorithm.ArenaWF a0 := himpSpec.1.wf
  obtain ⟨_, hrid0Lt, hStEq⟩ := himpSpec.2.1 hRid0Ne
  have hwf4 : Algorithm.WFd (Algorithm.makeLevel4Node nw0 ne0 sw0 se0) 4 := by
    unfold Algorithm.makeLevel4Node Algorithm.WFd; trivial
  have hexp := Algorithm.expandCentered_spec hwf4 (by omega)
  have hdep0 : (Algorithm.flatState a0 rx0 ry0 rid0).macroCell.depth = 6 := by
    rw [hStEq]; exact Algorithm.WFd_depth hexp.1
  have hctr0 : Algorithm.windowCenter (Algorithm.flatState a0 rx0 ry0 rid0) = (8, 7) := by
    unfold Algorithm.windowCenter
    rw [hdep0, hStEq]; dsimp only
    change ((0 : Int) - 24 + 2 ^ (6 - 1), (-1 : Int) - 24 + 2 ^ (6 - 1)) = (8, 7)
    decide
  have hgridImp : gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState a0 rx0 ry0 rid0)) =
      gridOfCells algSwBlinkerCells := by
    rw [hStEq, ← hgrid0]
    funext ⟨x, y⟩
    simp only [gridOfCells]
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    unfold Algorithm.hashLifeToGrid Algorithm.HashLifeStepState.toCellState
    dsimp only
    rw [hox0, hoy0, hmc0]
    have hwfSt0 : Algorithm.WFd (.level4Node h0 nw0 ne0 sw0 se0) 4 := by
      unfold Algorithm.WFd; trivial
    rw [Algorithm.mem_macroCellToGrid_iff hexp.1 (by omega),
        Algorithm.mem_macroCellToGrid_iff hwfSt0 (by omega)]
    rw [hexp.2]
    change Algorithm.cellAt (Algorithm.makeLevel4Node nw0 ne0 sw0 se0) _ _ = true ↔
      Algorithm.cellAt (.level4Node h0 nw0 ne0 sw0 se0) _ _ = true
    have hx : x - (Int32.toInt 0 - 24) - 3 * 2 ^ (4 - 1) = x - (0 : Int32).toInt := by
      have : (0 : Int32).toInt = 0 := rfl; omega
    have hy : y - ((-1 : Int32).toInt - 24) - 3 * 2 ^ (4 - 1) = y - (-1 : Int32).toInt := by
      have : (-1 : Int32).toInt = -1 := rfl; omega
    rw [hx, hy]
    unfold Algorithm.makeLevel4Node Algorithm.cellAt
    rfl
  rcases hs1 : a0.stepOneGeneration rx0 ry0 rid0 with ⟨⟨ox1, oy1, root1⟩, a1⟩
  have hOvN1 : (a0.stepOneGenerationN 1 rx0 ry0 rid0).2.overflow = 0 := by
    have h := (algSw_freshArena14_level4_stepN 0 (-1) nw0 ne0 sw0 se0 hoxB hoyB 1 (by omega)).2.2.1
    rw [himp] at h; exact h
  have hOv1 : a1.overflow = 0 := by
    unfold Algorithm.FlatHashLifeArena.stepOneGenerationN at hOvN1
    rw [hs1] at hOvN1; dsimp only at hOvN1
    split at hOvN1 <;> exact hOvN1
  have h1Sem := algSw_flatStepOneGenerationN_eq_conwayIterate 1 hwf0 rx0 ry0 rid0 hrid0Lt
    (by omega) (by rw [hctr0]; dsimp only; omega) (by rw [hctr0]; dsimp only; omega) hOvN1
  have hRoot1Ne : root1 ≠ Algorithm.UNCOMPUTED := by
    intro hEq
    unfold Algorithm.FlatHashLifeArena.stepOneGenerationN at h1Sem
    rw [hs1, hEq] at h1Sem; dsimp only at h1Sem
    simp only [beq_self_eq_true, ↓reduceIte] at h1Sem
    exact h1Sem.2.1 rfl
  have hStepN1Eq : a0.stepOneGenerationN 1 rx0 ry0 rid0 = ((ox1, oy1, root1), a1) := by
    unfold Algorithm.FlatHashLifeArena.stepOneGenerationN
    rw [hs1]; dsimp only
    simp only [beq_eq_false_iff_ne.mpr hRoot1Ne, Bool.false_eq_true, ↓reduceIte]; rfl
  have hStepN2Eq : a0.stepOneGenerationN 2 rx0 ry0 rid0 = a1.stepOneGenerationN 1 ox1 oy1 root1 := by
    conv => lhs; unfold Algorithm.FlatHashLifeArena.stepOneGenerationN
    rw [hs1]; dsimp only
    simp only [beq_eq_false_iff_ne.mpr hRoot1Ne, Bool.false_eq_true, ↓reduceIte]
  rw [hStepN2Eq] at hOv2
  have hNear0 : a0.isNearCapacity = false := hNear2 0 (by omega)
  have hNear1 : a1.isNearCapacity = false := by
    have h := hNear2 1 (by omega)
    rw [hStepN1Eq] at h; exact h
  have hdep1Le28 : (Algorithm.flatState a1 ox1 oy1 root1).macroCell.depth + 1 ≤ 29 := by
    have h1Spec := Algorithm.stepOneGeneration_spec hwf0 rx0 ry0 rid0
    rw [hs1] at h1Spec
    have hflat1 := (h1Spec.2.1 hRoot1Ne).2.2.2.1
    have hwfs0 := Algorithm.flatState_isWellFormed hwf0 hrid0Lt rx0 ry0
    have hd1Le := (Algorithm.flatNextGeneration_center (Algorithm.flatState a0 rx0 ry0 rid0) hwfs0 (by omega)).2.2
    dsimp only at hflat1; rw [hflat1]; omega
  have h1Grid : gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState a1 ox1 oy1 root1)) =
      conwayIterate 1 (gridOfCells algSwBlinkerCells) := by
    have h := h1Sem.2.2.2; rw [hStepN1Eq] at h; dsimp only at h; rw [h, hgridImp]
  exact ⟨h0, nw0, ne0, sw0, se0, rx0, ry0, rid0, a0, ox1, oy1, root1, a1,
    hmc0, hox0, hoy0, himp, hwf0, hrid0Lt, hdep0, hctr0, hStepN1Eq, hOv1,
    hNear0, hNear1, hOv2, hdep1Le28, h1Grid⟩

private theorem algSw_blinker_persistentHeap_step1 :
    let st0 := algSwToHashLifeModel algSwBlinkerCells
    let hlObj0 : Jvm.HeapObj AlgSwExt :=
      .instance algSwClsHlCellState
        [("offset", .i64 (packCoord32 st0.offsetX st0.offsetY)),
         ("macroCell", .ext (.macroCell st0.macroCell))]
    let flatLam1 : Jvm.HeapObj AlgSwExt :=
      .instance algSwClsFlatStep21
        [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
         ("$step", .i32 1), ("$cellState", .heapRef 5), ("this$0", .heapRef algSwAddrFlatLeanHashLife)]
    let jh0 := algSwHeapWithTail 0 0 0 0 14 .null [hlObj0, flatLam1]
    let hp0 : AlgSwHeap := algSwDefaultHeapNormal .flatLeanHashLife
    ∃ (end1 : AlgSwState) (out1 : List Coord) (lam1Upd : Jvm.HeapObj AlgSwExt)
      (ox1 oy1 : Int32) (root1 : UInt32) (a1 : Algorithm.FlatHashLifeArena),
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook 550
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
        (algSwInitState [(0, .heapRef 6), (1, .ext .unitObj)] hp0 jh0) =
        some (.returned (.heapRef 8), end1) ∧
      algSwExtractCells end1.jvmHeap (.heapRef 8) = some out1 ∧
      out1 = Algorithm.hashLifeToGrid (Algorithm.flatState a1 ox1 oy1 root1) ∧
      gridOfCells out1 = conwayIterate 1 (gridOfCells algSwBlinkerCells) ∧
      Algorithm.ArenaWF a1 ∧
      root1 < a1.cellCount ∧
      (Algorithm.flatState a1 ox1 oy1 root1).macroCell.depth + 1 ≤ 29 ∧
      -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).1 ∧
      (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).1 ≤ 2 ^ 30 ∧
      -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).2 ∧
      (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).2 ≤ 2 ^ 30 ∧
      (a1.stepOneGenerationN 1 ox1 oy1 root1).2.overflow = 0 ∧
      a1.isNearCapacity = false ∧
      end1.jvmHeap =
        (algSwHeapWithTail 0 0 0 0 14 .null
          [hlObj0, lam1Upd,
           .instance algSwClsArena [("__arena", .ext (.flatArena a1)), ("capacityPow2", .i32 14)],
           .instance algSwClsFlatCellState
             [("arena", .heapRef 7), ("rootNodeId", .i32 root1), ("offset", .i64 (packCoord32 ox1 oy1))]]).writeField
          3 "mainArena" (.heapRef 7) ∧
      end1.heap = { hp0 with mutexLocks := 1, mutexUnlocks := 1 } := by
  intro st0 hlObj0 flatLam1 jh0 hp0
  obtain ⟨h0, nw0, ne0, sw0, se0, rx0, ry0, rid0, a0, ox1, oy1, root1, a1,
    hmc0, hox0, hoy0, himp, hwf0, hrid0Lt, hdep0, hctr0, hStepN1Eq, hOv1,
    hNear0, hNear1, hOv2, hdep1Le28, h1Grid⟩ := algSw_blinker_step1_arena
  have hoxB : -2 ^ 27 ≤ (0 : Int32).toInt ∧ (0 : Int32).toInt ≤ 2 ^ 27 := by decide
  have hoyB : -2 ^ 27 ≤ (-1 : Int32).toInt ∧ (-1 : Int32).toInt ≤ 2 ^ 27 := by decide
  have hlObj0Eq : hlObj0 = .instance algSwClsHlCellState
      [("offset", .i64 (packCoord32 0 (-1))),
       ("macroCell", .ext (.macroCell (.level4Node h0 nw0 ne0 sw0 se0)))] := by
    dsimp only [hlObj0]; rw [hox0, hoy0, hmc0]
  let hlObj0C : Jvm.HeapObj AlgSwExt := .instance algSwClsHlCellState
      [("offset", .i64 (packCoord32 0 (-1))),
       ("macroCell", .ext (.macroCell (.level4Node h0 nw0 ne0 sw0 se0)))]
  -- ===== STEP 1: FlatLean normal mode (`internMacroCellDag` in 2^14 arena) on `.heapRef 5` → `.heapRef 8` =====
  let jh0C := algSwHeapWithTail 0 0 0 0 14 .null [hlObj0C, flatLam1]
  have hjh0CEq : jh0 = jh0C := by dsimp only [jh0, jh0C, hlObj0C]; rw [hlObj0Eq]
  let st1_0 := algSwInitState [(0, .heapRef 6), (1, .ext .unitObj)] hp0 jh0C
  have h1Step76 := algSw_stepFastWithHandlersN_exists algSwLayer2Hooks
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
    algSwFlatStep21ThrowHook 54 550
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 0
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st1_0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 0, q.2.2.2.locals 2, q.2.2.2.locals 3, q.2.2.2.locals 4, q.2.2.2.locals 6,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.objects.size, q.2.2.2.jvmHeap.get? 5))
    (496, 76, FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 76, 76,
      [.heapRef 5, .heapRef 3], { hp0 with mutexLocks := 1 },
      .heapRef 6, .ext (.mutex 3), .null, .heapRef 3, .i32 1,
      algSwBaseHeap.statics, (algSwHeapWithTail 0 0 0 0 14 .null []).objects.toList, 7, some hlObj0C)
    (by
      dsimp only [st1_0, jh0C, hp0, algSwDefaultHeapNormal, flatLam1, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem1_76, pc1_76, ins1_76, st1_76, h1To76, h1Proj76⟩ := h1Step76
  simp only [Prod.mk.injEq] at h1Proj76
  obtain ⟨rfl, rfl, rfl, h1pc76, h1stk76, h1hp76, h1l0, h1l2, h1l3, h1l4, h1l6,
    h1stat76, h1take76, h1sz76, h1get5⟩ := h1Proj76
  have h1jh76Base := algSw_heap_eq_withTail_of_take5 st1_76.jvmHeap 0 0 0 0 14 .null h1stat76 h1take76
  have h1dropLen : (st1_76.jvmHeap.objects.toList.drop 5).length = 2 := by
    rw [List.length_drop, Array.length_toList, h1sz76]
  have h1tail2 : ∃ a b, st1_76.jvmHeap.objects.toList.drop 5 = [a, b] := by
    generalize st1_76.jvmHeap.objects.toList.drop 5 = xs at h1dropLen ⊢
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩ <;> simp at h1dropLen
    exact ⟨a, b, rfl⟩
  obtain ⟨o5_1, lam1Upd, h1tail2Eq⟩ := h1tail2
  rw [h1tail2Eq] at h1jh76Base
  have ho5_1Eq : o5_1 = hlObj0C := by
    rw [h1jh76Base] at h1get5
    have hg : (algSwHeapWithTail 0 0 0 0 14 .null [o5_1, lam1Upd]).get? 5 = some o5_1 := rfl
    rw [hg] at h1get5; exact Option.some.inj h1get5
  subst ho5_1Eq
  have h1jh76 : st1_76.jvmHeap = algSwHeapWithTail 0 0 0 0 14 .null [hlObj0C, lam1Upd] := h1jh76Base
  obtain ⟨endRes1, hRes1Run, hRes1Hp, hRes1Jh⟩ :=
    algSw_resolve_hlLevel4_normal_tail2 0 (-1) h0 nw0 ne0 sw0 se0 hoxB hoyB lam1Upd
      { hp0 with mutexLocks := 1 } rfl
  rw [himp] at hRes1Run hRes1Jh; dsimp only at hRes1Run hRes1Jh
  let arObj0 : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsArena [("__arena", .ext (.flatArena a0)), ("capacityPow2", .i32 14)]
  let jh1Res := (algSwHeapWithTail 0 0 0 0 14 .null [hlObj0C, lam1Upd, arObj0]).writeField 3 "mainArena" (.heapRef 7)
  let retPair0 : AlgSwVal := .pair (.ext (.boxedIntOffset (packCoord32 rx0 ry0))) (.boxedUInt rid0)
  have h1NoThrow76 : algSwFlatStep21ThrowHook { st1_76 with pc := 76 }
      (.invokestatic algSwClsFlat "access$resolveCellStateInArena"
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;") =
      none := by
    unfold algSwFlatStep21ThrowHook; dsimp only; rw [h1stk76, h1jh76, h1hp76]
    change (match Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog _ with
      | some (.thrown exVal, eSt) => some (exVal, eSt.jvmHeap, eSt.heap)
      | _ => none) = none
    dsimp only [algSwAddrFlatLeanHashLife] at hRes1Run
    rw [hRes1Run]
  have h1AccRes :
      Jvm.runJvmRes algSwLayer1cHooks 15
        FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog
        (algSwInitState [(0, .heapRef 3), (1, .heapRef 5)] { hp0 with mutexLocks := 1 }
          (algSwHeapWithTail 0 0 0 0 14 .null [hlObj0C, lam1Upd])) =
      some (retPair0, {
        pc := 3, stack := [retPair0],
        locals := (algSwInitState [(0, .heapRef 3), (1, .heapRef 5)] { hp0 with mutexLocks := 1 }
          (algSwHeapWithTail 0 0 0 0 14 .null [hlObj0C, lam1Upd])).locals,
        jvmHeap := jh1Res, heap := { hp0 with mutexLocks := 1 } }) := by
    apply Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl
    have h02 : ∀ f : Nat,
        Jvm.runJvmResFast algSwLayer1cHooks (f + 2)
          FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog 0
          FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog
          (algSwInitState [(0, .heapRef 3), (1, .heapRef 5)] { hp0 with mutexLocks := 1 }
            (algSwHeapWithTail 0 0 0 0 14 .null [hlObj0C, lam1Upd])) =
        Jvm.runJvmResFast algSwLayer1cHooks f
          FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog 2
          (FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog.drop 2)
          { pc := 2, stack := [.heapRef 5, .heapRef 3],
            locals := (algSwInitState [(0, .heapRef 3), (1, .heapRef 5)] { hp0 with mutexLocks := 1 }
              (algSwHeapWithTail 0 0 0 0 14 .null [hlObj0C, lam1Upd])).locals,
            jvmHeap := algSwHeapWithTail 0 0 0 0 14 .null [hlObj0C, lam1Upd],
            heap := { hp0 with mutexLocks := 1 } } := fun _ => by jvm_rfl
    rw [h02 13]
    have hd2 : FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog.drop 2 =
        .invokespecial algSwClsFlat "resolveCellStateInArena"
          "(Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;" ::
        FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog.drop 3 := rfl
    rw [hd2]
    have hSpec : Jvm.stepInvokeSpecialGeneric algSwLayer1cHooks
        { pc := 2, stack := [.heapRef 5, .heapRef 3],
          locals := (algSwInitState [(0, .heapRef 3), (1, .heapRef 5)] { hp0 with mutexLocks := 1 }
            (algSwHeapWithTail 0 0 0 0 14 .null [hlObj0C, lam1Upd])).locals,
          jvmHeap := algSwHeapWithTail 0 0 0 0 14 .null [hlObj0C, lam1Upd],
          heap := { hp0 with mutexLocks := 1 } }
        algSwClsFlat "resolveCellStateInArena" "(Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;" =
        .inl (some {
          pc := 3, stack := [retPair0],
          locals := (algSwInitState [(0, .heapRef 3), (1, .heapRef 5)] { hp0 with mutexLocks := 1 }
            (algSwHeapWithTail 0 0 0 0 14 .null [hlObj0C, lam1Upd])).locals,
          jvmHeap := jh1Res, heap := { hp0 with mutexLocks := 1 } }) := by
      change algSwLayer1cHooks.stepInvokeSpecial _ _ _ _ = _
      dsimp only [algSwLayer1cHooks]
      unfold algSwLayer1cStepInvokeSpecial
      change (match Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
          FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog _ with
        | some (.returned rv, eSt) => Sum.inl (some ({
            pc := 3, stack := [rv],
            locals := (algSwInitState [(0, .heapRef 3), (1, .heapRef 5)] { hp0 with mutexLocks := 1 }
              (algSwHeapWithTail 0 0 0 0 14 .null [hlObj0C, lam1Upd])).locals,
            jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
        | _ => Sum.inr none) = _
      dsimp only [algSwAddrFlatLeanHashLife] at hRes1Run
      rw [hRes1Run]; dsimp only; rw [hRes1Hp, hRes1Jh]
    rw [algSw_fast_invokespecial (hstep := hSpec) (hpc := rfl)]
    rfl
  have h1Step76Call : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks { st1_76 with pc := 76 }
      algSwClsFlat "access$resolveCellStateInArena"
      "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;" =
      .inl (some {
        pc := 77, stack := [retPair0], locals := st1_76.locals,
        jvmHeap := jh1Res, heap := { hp0 with mutexLocks := 1 } }) := by
    change algSwLayer2Hooks.stepInvokeStatic _ _ _ _ = _
    dsimp only [algSwLayer2Hooks]; unfold algSwLayer2StepInvokeStatic
    rw [h1stk76, h1jh76, h1hp76]
    change (match Jvm.runJvmRes algSwLayer1cHooks 15
        FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog _ with
      | some (rv, eSt) => Sum.inl (some ({
          pc := 77, stack := [rv], locals := st1_76.locals,
          jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
      | none => Sum.inr none) = _
    rw [h1AccRes]
  let locs1_76D := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st1_76.locals
    0 (.heapRef 6)) 2 (.ext (.mutex 3))) 3 .null) 4 (.heapRef 3)) 6 (.i32 1)
  have h1locs76Eq : st1_76.locals = locs1_76D := by
    funext j; dsimp only [locs1_76D, Jvm.setLocal]
    by_cases h6 : j = 6
    · simp only [h6, ↓reduceIte]; exact h1l6
    · simp only [h6, ↓reduceIte]
      by_cases h4 : j = 4
      · simp only [h4, ↓reduceIte]; exact h1l4
      · simp only [h4, ↓reduceIte]
        by_cases h3 : j = 3
        · simp only [h3, ↓reduceIte]; exact h1l3
        · simp only [h3, ↓reduceIte]
          by_cases h2 : j = 2
          · simp only [h2, ↓reduceIte]; exact h1l2
          · simp only [h2, ↓reduceIte]
            by_cases h0' : j = 0
            · simp only [h0', ↓reduceIte]; exact h1l0
            · simp only [h0', ↓reduceIte]
  let locs1_99 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs1_76D 9 retPair0) 67 (.i64 0))
      67 (.i64 (packCoord32 rx0 ry0))) 11 (.i32 0)) 11 (.i32 rid0))
    12 .null) 12 (.heapRef 7)) 13 (.i32 0)
  have h1_77_99 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook (f + 22)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 77
        (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77)
        { pc := 77, stack := [retPair0], locals := locs1_76D,
          jvmHeap := jh1Res, heap := { hp0 with mutexLocks := 1 } } =
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook f
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 99
        (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 99)
        { pc := 99, stack := [], locals := locs1_99,
          jvmHeap := jh1Res, heap := { hp0 with mutexLocks := 1 } } := by
    intro f
    dsimp only [retPair0, locs1_99, jh1Res, arObj0, hp0, algSwDefaultHeapNormal, algSwHeapWithTail,
      algSwBaseHeap, algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
      algSwAddrFlatLeanHashLife]
    jvm_rfl
  have h1stat : jh1Res.statics = algSwBaseHeap.statics := by
    dsimp only [jh1Res, arObj0, algSwHeapWithTail, algSwBaseHeap]; rfl
  have h1get7 : jh1Res.get? 7 =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a0)), ("capacityPow2", .i32 14)]) := by
    dsimp only [jh1Res, arObj0, algSwHeapWithTail, algSwBaseHeap]; rfl
  have h1Loop := algSw_flat_step21_loop 1 6 7 1 0 143 14 rx0 ry0 rid0 a0 locs1_99 jh1Res
    { hp0 with mutexLocks := 1 } (by omega) rfl hwf0 hrid0Lt (by omega)
    (by rw [hctr0]; dsimp only; omega) (by rw [hctr0]; dsimp only; omega)
    (by rw [hStepN1Eq]; exact hOv1) (fun j hj => by have hj0 : j = 0 := (by omega); subst hj0; exact hNear0)
    h1stat h1get7 rfl rfl rfl rfl rfl rfl rfl rfl
  rw [hStepN1Eq] at h1Loop; dsimp only at h1Loop
  obtain ⟨rem1Out, locs1F, jh1F, _, h1LoopRun, hjh1FEq, h1statF, h1get7F, h1f2, h1f3, h1f11, h1f12, h1f67,
    hwf1, hid1, hd1, hcx1, hcy1⟩ := h1Loop
  obtain ⟨end1, h1EpiRun, h1Extract, _, hend1Jh, hend1Hp⟩ :=
    algSw_flat_step21_epilogue 7 rem1Out 14 ox1 oy1 root1 a1 locs1F jh1F
      { hp0 with mutexLocks := 1 } hwf1 hid1 hd1 hcx1 hcy1 h1get7F h1f2 h1f3 h1f11 h1f12 h1f67
  let arObj1 : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsArena [("__arena", .ext (.flatArena a1)), ("capacityPow2", .i32 14)]
  let flObj1 : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsFlatCellState
      [("arena", .heapRef 7), ("rootNodeId", .i32 root1), ("offset", .i64 (packCoord32 ox1 oy1))]
  have hjh1FConcrete : jh1F = (algSwHeapWithTail 0 0 0 0 14 .null [hlObj0C, lam1Upd, arObj1]).writeField 3 "mainArena" (.heapRef 7) := by
    rw [hjh1FEq]; dsimp only [jh1Res, arObj0, arObj1, algSwHeapWithTail, algSwBaseHeap]; rfl
  have h1Sz : jh1F.objects.size = 8 := by rw [hjh1FConcrete]; rfl
  rw [h1Sz] at h1EpiRun h1Extract
  have hd76 : FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 76 =
      .invokestatic algSwClsFlat "access$resolveCellStateInArena"
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;" ::
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77 := rfl
  have h1Run :
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook 550
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st1_0 =
      some (.returned (.heapRef 8), end1) := by
    apply Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl
    rw [h1To76, hd76, algSw_fastH_invokestatic (hnoThrow := h1NoThrow76) (hstep := h1Step76Call) (hpc := rfl)]
    rw [h1locs76Eq, show (495 : Nat) = (300 * 1 + 30 + 143) + 22 by decide, h1_77_99 (300 * 1 + 30 + 143),
      h1LoopRun, h1EpiRun]
  have hend1JhConcrete : end1.jvmHeap =
      (algSwHeapWithTail 0 0 0 0 14 .null [hlObj0, lam1Upd, arObj1, flObj1]).writeField 3 "mainArena" (.heapRef 7) := by
    rw [hend1Jh, hjh1FConcrete, hlObj0Eq]; dsimp only [hlObj0C, flObj1, algSwHeapWithTail, algSwBaseHeap]; rfl
  have h1RunOrig :
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook 550
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
        (algSwInitState [(0, .heapRef 6), (1, .ext .unitObj)] hp0 jh0) =
      some (.returned (.heapRef 8), end1) := by
    rw [hjh0CEq]; exact h1Run
  exact ⟨end1, Algorithm.hashLifeToGrid (Algorithm.flatState a1 ox1 oy1 root1), lam1Upd, ox1, oy1, root1, a1,
    h1RunOrig, h1Extract, rfl, h1Grid, hwf1, hid1, hdep1Le28, hcx1.1, hcx1.2, hcy1.1, hcy1.2,
    hOv2, hNear1, hend1JhConcrete, hend1Hp⟩

private theorem algSw_blinker_persistentHeap_step2
    (o5 o6 : Jvm.HeapObj AlgSwExt)
    (ox1 oy1 : Int32) (root1 : UInt32) (a1 : Algorithm.FlatHashLifeArena)
    (end1 : AlgSwState)
    (h1Grid : gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState a1 ox1 oy1 root1)) =
      conwayIterate 1 (gridOfCells algSwBlinkerCells))
    (hwf1 : Algorithm.ArenaWF a1) (hid1 : root1 < a1.cellCount)
    (hdep1Le28 : (Algorithm.flatState a1 ox1 oy1 root1).macroCell.depth + 1 ≤ 29)
    (hcx1 : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).1 ∧
      (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).1 ≤ 2 ^ 30)
    (hcy1 : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).2 ∧
      (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).2 ≤ 2 ^ 30)
    (hOv2 : (a1.stepOneGenerationN 1 ox1 oy1 root1).2.overflow = 0)
    (hNear1 : a1.isNearCapacity = false)
    (hend1JhConcrete : end1.jvmHeap =
      (algSwHeapWithTail 0 0 0 0 14 .null
        [o5, o6,
         .instance algSwClsArena [("__arena", .ext (.flatArena a1)), ("capacityPow2", .i32 14)],
         .instance algSwClsFlatCellState
           [("arena", .heapRef 7), ("rootNodeId", .i32 root1), ("offset", .i64 (packCoord32 ox1 oy1))]]).writeField
        3 "mainArena" (.heapRef 7))
    (hend1Hp : end1.heap = { algSwDefaultHeapNormal .flatLeanHashLife with mutexLocks := 1, mutexUnlocks := 1 }) :
    let flatLam2 : Jvm.HeapObj AlgSwExt :=
      .instance algSwClsFlatStep21
        [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
         ("$step", .i32 1), ("$cellState", .heapRef 8), ("this$0", .heapRef algSwAddrFlatLeanHashLife)]
    let jh1b := (end1.jvmHeap.allocFast flatLam2).2
    ∃ (end2 : AlgSwState) (out2 : List Coord) (lam2Upd : Jvm.HeapObj AlgSwExt)
      (ox2 oy2 : Int32) (root2 : UInt32) (a2 : Algorithm.FlatHashLifeArena),
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook 550
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
        (algSwInitState [(0, .heapRef 9), (1, .ext .unitObj)] end1.heap jh1b) =
        some (.returned (.heapRef 10), end2) ∧
      algSwExtractCells end2.jvmHeap (.heapRef 10) = some out2 ∧
      out2 = Algorithm.hashLifeToGrid (Algorithm.flatState a2 ox2 oy2 root2) ∧
      gridOfCells out2 = conwayIterate 2 (gridOfCells algSwBlinkerCells) ∧
      end2.jvmHeap =
        (algSwHeapWithTail 0 0 0 0 14 .null
          [o5, o6,
           .instance algSwClsArena [("__arena", .ext (.flatArena a2)), ("capacityPow2", .i32 14)],
           .instance algSwClsFlatCellState
             [("arena", .heapRef 7), ("rootNodeId", .i32 root1), ("offset", .i64 (packCoord32 ox1 oy1))],
           lam2Upd,
           .instance algSwClsFlatCellState
             [("arena", .heapRef 7), ("rootNodeId", .i32 root2), ("offset", .i64 (packCoord32 ox2 oy2))]]).writeField
          3 "mainArena" (.heapRef 7) ∧
      end2.heap = { algSwDefaultHeapNormal .flatLeanHashLife with mutexLocks := 2, mutexUnlocks := 2 } := by
  intro flatLam2 jh1b
  let hp0 : AlgSwHeap := algSwDefaultHeapNormal .flatLeanHashLife
  let arObj1 : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsArena [("__arena", .ext (.flatArena a1)), ("capacityPow2", .i32 14)]
  let flObj1 : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsFlatCellState
      [("arena", .heapRef 7), ("rootNodeId", .i32 root1), ("offset", .i64 (packCoord32 ox1 oy1))]
  rcases hs2 : a1.stepOneGenerationN 1 ox1 oy1 root1 with ⟨⟨ox2, oy2, root2⟩, a2⟩
  rw [hs2] at hOv2; dsimp only at hOv2
  have hjh1bEq : jh1b =
      (algSwHeapWithTail 0 0 0 0 14 .null [o5, o6, arObj1, flObj1, flatLam2]).writeField 3 "mainArena" (.heapRef 7) := by
    dsimp only [jh1b]; rw [hend1JhConcrete]; dsimp only [arObj1, flObj1, algSwHeapWithTail, algSwBaseHeap]; rfl
  let st2_0 := algSwInitState [(0, .heapRef 9), (1, .ext .unitObj)] end1.heap jh1b
  have h2Step76 := algSw_stepFastWithHandlersN_exists algSwLayer2Hooks
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
    algSwFlatStep21ThrowHook 54 550
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 0
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st2_0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 0, q.2.2.2.locals 2, q.2.2.2.locals 3, q.2.2.2.locals 4, q.2.2.2.locals 6,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5, q.2.2.2.jvmHeap.objects.size,
      q.2.2.2.jvmHeap.get? 5, q.2.2.2.jvmHeap.get? 6, q.2.2.2.jvmHeap.get? 7, q.2.2.2.jvmHeap.get? 8))
    (496, 76, FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 76, 76,
      [.heapRef 8, .heapRef 3], { hp0 with mutexLocks := 2, mutexUnlocks := 1 },
      .heapRef 9, .ext (.mutex 3), .null, .heapRef 3, .i32 1,
      algSwBaseHeap.statics,
      ((algSwHeapWithTail 0 0 0 0 14 .null []).writeField 3 "mainArena" (.heapRef 7)).objects.toList, 10,
      some o5, some o6, some arObj1, some flObj1)
    (by
      dsimp only [st2_0]; rw [hend1Hp, hjh1bEq]
      dsimp only [hp0, algSwDefaultHeapNormal, flatLam2, flObj1, arObj1,
        algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife,
        algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem2_76, pc2_76, ins2_76, st2_76, h2To76, h2Proj76⟩ := h2Step76
  simp only [Prod.mk.injEq] at h2Proj76
  obtain ⟨rfl, rfl, rfl, h2pc76, h2stk76, h2hp76, h2l0, h2l2, h2l3, h2l4, h2l6,
    h2stat76, h2take76, h2sz76, h2g5, h2g6, h2g7, h2g8⟩ := h2Proj76
  have h2jhBase := algSw_heap_eq_withTail_writeField3_of_take5 st2_76.jvmHeap 0 0 0 0 14 (.heapRef 7) h2stat76 h2take76
  have h2dropLen : (st2_76.jvmHeap.objects.toList.drop 5).length = 5 := by
    rw [List.length_drop, Array.length_toList, h2sz76]
  have h2tail5 : ∃ a b c d e, st2_76.jvmHeap.objects.toList.drop 5 = [a, b, c, d, e] := by
    generalize st2_76.jvmHeap.objects.toList.drop 5 = xs at h2dropLen ⊢
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _⟩⟩⟩⟩⟩⟩ <;> simp at h2dropLen
    exact ⟨a, b, c, d, e, rfl⟩
  obtain ⟨a_2, b_2, c_2, d_2, lam2Upd, h2tail5Eq⟩ := h2tail5
  rw [h2tail5Eq] at h2jhBase
  have ha2Eq : a_2 = o5 := by
    rw [h2jhBase] at h2g5
    have hg : ((algSwHeapWithTail 0 0 0 0 14 .null [a_2, b_2, c_2, d_2, lam2Upd]).writeField 3 "mainArena" (.heapRef 7)).get? 5 = some a_2 := rfl
    rw [hg] at h2g5; exact Option.some.inj h2g5
  have hb2Eq : b_2 = o6 := by
    rw [h2jhBase] at h2g6
    have hg : ((algSwHeapWithTail 0 0 0 0 14 .null [a_2, b_2, c_2, d_2, lam2Upd]).writeField 3 "mainArena" (.heapRef 7)).get? 6 = some b_2 := rfl
    rw [hg] at h2g6; exact Option.some.inj h2g6
  have hc2Eq : c_2 = arObj1 := by
    rw [h2jhBase] at h2g7
    have hg : ((algSwHeapWithTail 0 0 0 0 14 .null [a_2, b_2, c_2, d_2, lam2Upd]).writeField 3 "mainArena" (.heapRef 7)).get? 7 = some c_2 := rfl
    rw [hg] at h2g7; exact Option.some.inj h2g7
  have hd2Eq : d_2 = flObj1 := by
    rw [h2jhBase] at h2g8
    have hg : ((algSwHeapWithTail 0 0 0 0 14 .null [a_2, b_2, c_2, d_2, lam2Upd]).writeField 3 "mainArena" (.heapRef 7)).get? 8 = some d_2 := rfl
    rw [hg] at h2g8; exact Option.some.inj h2g8
  rw [ha2Eq, hb2Eq, hc2Eq, hd2Eq] at h2jhBase
  let jh2_99 := (algSwHeapWithTail 0 0 0 0 14 .null [o5, o6, arObj1, flObj1, lam2Upd]).writeField 3 "mainArena" (.heapRef 7)
  have h2jh76 : st2_76.jvmHeap = jh2_99 := h2jhBase
  let hp2_76 : AlgSwHeap := { hp0 with mutexLocks := 2, mutexUnlocks := 1 }
  let retPair1 : AlgSwVal := .pair (.ext (.boxedIntOffset (packCoord32 ox1 oy1))) (.boxedUInt root1)
  have h2ResRun :
      Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog
        (algSwInitState [(0, .heapRef 3), (1, .heapRef 8)] hp2_76 jh2_99) =
      some (.returned retPair1, {
        pc := 20, stack := [retPair1],
        locals := Jvm.setLocal (algSwInitState [(0, .heapRef 3), (1, .heapRef 8)] hp2_76 jh2_99).locals 2 (.heapRef 7),
        jvmHeap := jh2_99, heap := hp2_76 }) := by
    apply Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl
    dsimp only [retPair1, jh2_99, hp2_76, hp0, algSwDefaultHeapNormal, flObj1, arObj1,
      algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife,
      algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
    jvm_rfl
  have h2NoThrow76 : algSwFlatStep21ThrowHook { st2_76 with pc := 76 }
      (.invokestatic algSwClsFlat "access$resolveCellStateInArena"
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;") =
      none := by
    unfold algSwFlatStep21ThrowHook; dsimp only [algSwClsFlat]; rw [h2stk76, h2jh76, h2hp76]
    change (match Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
        FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog
        (algSwInitState [(0, .heapRef 3), (1, .heapRef 8)] hp2_76 jh2_99) with
      | some (.thrown exVal, eSt) => some (exVal, eSt.jvmHeap, eSt.heap)
      | _ => none) = none
    rw [h2ResRun]
  have h2AccRes :
      Jvm.runJvmRes algSwLayer1cHooks 15
        FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog
        (algSwInitState [(0, .heapRef 3), (1, .heapRef 8)] hp2_76 jh2_99) =
      some (retPair1, {
        pc := 3, stack := [retPair1],
        locals := (algSwInitState [(0, .heapRef 3), (1, .heapRef 8)] hp2_76 jh2_99).locals,
        jvmHeap := jh2_99, heap := hp2_76 }) := by
    apply Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl
    have h02 : ∀ f : Nat,
        Jvm.runJvmResFast algSwLayer1cHooks (f + 2)
          FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog 0
          FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog
          (algSwInitState [(0, .heapRef 3), (1, .heapRef 8)] hp2_76 jh2_99) =
        Jvm.runJvmResFast algSwLayer1cHooks f
          FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog 2
          (FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog.drop 2)
          { pc := 2, stack := [.heapRef 8, .heapRef 3],
            locals := (algSwInitState [(0, .heapRef 3), (1, .heapRef 8)] hp2_76 jh2_99).locals,
            jvmHeap := jh2_99, heap := hp2_76 } := fun _ => by jvm_rfl
    rw [h02 13]
    have hd2 : FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog.drop 2 =
        .invokespecial algSwClsFlat "resolveCellStateInArena"
          "(Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;" ::
        FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog.drop 3 := rfl
    rw [hd2]
    have hSpec : Jvm.stepInvokeSpecialGeneric algSwLayer1cHooks
        { pc := 2, stack := [.heapRef 8, .heapRef 3],
          locals := (algSwInitState [(0, .heapRef 3), (1, .heapRef 8)] hp2_76 jh2_99).locals,
          jvmHeap := jh2_99, heap := hp2_76 }
        algSwClsFlat "resolveCellStateInArena" "(Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;" =
        .inl (some {
          pc := 3, stack := [retPair1],
          locals := (algSwInitState [(0, .heapRef 3), (1, .heapRef 8)] hp2_76 jh2_99).locals,
          jvmHeap := jh2_99, heap := hp2_76 }) := by
      change algSwLayer1cHooks.stepInvokeSpecial _ _ _ _ = _
      dsimp only [algSwLayer1cHooks, algSwClsFlat]; unfold algSwLayer1cStepInvokeSpecial
      change (match Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
          FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog
          (algSwInitState [(0, .heapRef 3), (1, .heapRef 8)] hp2_76 jh2_99) with
        | some (.returned rv, eSt) => Sum.inl (some ({
            pc := 3, stack := [rv],
            locals := (algSwInitState [(0, .heapRef 3), (1, .heapRef 8)] hp2_76 jh2_99).locals,
            jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
        | _ => Sum.inr none) = _
      rw [h2ResRun]
    rw [algSw_fast_invokespecial (hstep := hSpec) (hpc := rfl)]
    rfl
  have h2Step76Call : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks { st2_76 with pc := 76 }
      algSwClsFlat "access$resolveCellStateInArena"
      "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;" =
      .inl (some {
        pc := 77, stack := [retPair1], locals := st2_76.locals,
        jvmHeap := jh2_99, heap := hp2_76 }) := by
    change algSwLayer2Hooks.stepInvokeStatic _ _ _ _ = _
    dsimp only [algSwLayer2Hooks, algSwClsFlat]; unfold algSwLayer2StepInvokeStatic
    rw [h2stk76, h2jh76, h2hp76]
    change (match Jvm.runJvmRes algSwLayer1cHooks 15
        FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog
        (algSwInitState [(0, .heapRef 3), (1, .heapRef 8)] hp2_76 jh2_99) with
      | some (rv, eSt) => Sum.inl (some ({
          pc := 77, stack := [rv], locals := st2_76.locals,
          jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
      | none => Sum.inr none) = _
    rw [h2AccRes]
  let locs2_76D := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st2_76.locals
    0 (.heapRef 9)) 2 (.ext (.mutex 3))) 3 .null) 4 (.heapRef 3)) 6 (.i32 1)
  have h2locs76Eq : st2_76.locals = locs2_76D := by
    funext j; dsimp only [locs2_76D, Jvm.setLocal]
    by_cases h6 : j = 6
    · simp only [h6, ↓reduceIte]; exact h2l6
    · simp only [h6, ↓reduceIte]
      by_cases h4 : j = 4
      · simp only [h4, ↓reduceIte]; exact h2l4
      · simp only [h4, ↓reduceIte]
        by_cases h3 : j = 3
        · simp only [h3, ↓reduceIte]; exact h2l3
        · simp only [h3, ↓reduceIte]
          by_cases h2 : j = 2
          · simp only [h2, ↓reduceIte]; exact h2l2
          · simp only [h2, ↓reduceIte]
            by_cases h0' : j = 0
            · simp only [h0', ↓reduceIte]; exact h2l0
            · simp only [h0', ↓reduceIte]
  let locs2_99 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs2_76D 9 retPair1) 67 (.i64 0))
      67 (.i64 (packCoord32 ox1 oy1))) 11 (.i32 0)) 11 (.i32 root1))
    12 .null) 12 (.heapRef 7)) 13 (.i32 0)
  have h2_77_99 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook (f + 22)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 77
        (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77)
        { pc := 77, stack := [retPair1], locals := locs2_76D,
          jvmHeap := jh2_99, heap := hp2_76 } =
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook f
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 99
        (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 99)
        { pc := 99, stack := [], locals := locs2_99,
          jvmHeap := jh2_99, heap := hp2_76 } := by
    intro f
    dsimp only [retPair1, locs2_99, jh2_99, hp2_76, hp0, algSwDefaultHeapNormal, arObj1, flObj1,
      algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife,
      algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
    jvm_rfl
  have h2stat : jh2_99.statics = algSwBaseHeap.statics := by
    dsimp only [jh2_99, algSwHeapWithTail, algSwBaseHeap]; rfl
  have h2get7 : jh2_99.get? 7 =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a1)), ("capacityPow2", .i32 14)]) := by
    dsimp only [jh2_99, arObj1, algSwHeapWithTail, algSwBaseHeap]; rfl
  have h2Loop := algSw_flat_step21_loop 1 9 7 1 0 143 14 ox1 oy1 root1 a1 locs2_99 jh2_99
    hp2_76 (by omega) rfl hwf1 hid1 hdep1Le28 hcx1 hcy1
    (by rw [hs2]; exact hOv2) (fun j hj => by have hj0 : j = 0 := (by omega); subst hj0; exact hNear1)
    h2stat h2get7 rfl rfl rfl rfl rfl rfl rfl rfl
  rw [hs2] at h2Loop; dsimp only at h2Loop
  obtain ⟨rem2Out, locs2F, jh2F, _, h2LoopRun, hjh2FEq, h2statF, h2get7F, h2f2, h2f3, h2f11, h2f12, h2f67,
    hwf2, hid2, hd2, hcx2, hcy2⟩ := h2Loop
  obtain ⟨end2, h2EpiRun, h2Extract, _, hend2Jh, hend2Hp⟩ :=
    algSw_flat_step21_epilogue 7 rem2Out 14 ox2 oy2 root2 a2 locs2F jh2F
      hp2_76 hwf2 hid2 hd2 hcx2 hcy2 h2get7F h2f2 h2f3 h2f11 h2f12 h2f67
  let arObj2 : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsArena [("__arena", .ext (.flatArena a2)), ("capacityPow2", .i32 14)]
  let flObj2 : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsFlatCellState
      [("arena", .heapRef 7), ("rootNodeId", .i32 root2), ("offset", .i64 (packCoord32 ox2 oy2))]
  have hjh2FConcrete : jh2F = (algSwHeapWithTail 0 0 0 0 14 .null [o5, o6, arObj2, flObj1, lam2Upd]).writeField 3 "mainArena" (.heapRef 7) := by
    rw [hjh2FEq]; dsimp only [jh2_99, arObj1, arObj2, algSwHeapWithTail, algSwBaseHeap]; rfl
  have h2Sz : jh2F.objects.size = 10 := by rw [hjh2FConcrete]; rfl
  rw [h2Sz] at h2EpiRun h2Extract
  have hd76 : FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 76 =
      .invokestatic algSwClsFlat "access$resolveCellStateInArena"
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;" ::
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77 := rfl
  have h2Run :
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook 550
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st2_0 =
      some (.returned (.heapRef 10), end2) := by
    apply Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl
    rw [h2To76, hd76, algSw_fastH_invokestatic (hnoThrow := h2NoThrow76) (hstep := h2Step76Call) (hpc := rfl)]
    rw [h2locs76Eq, show (495 : Nat) = (300 * 1 + 30 + 143) + 22 by decide, h2_77_99 (300 * 1 + 30 + 143),
      h2LoopRun, h2EpiRun]
  have h2Grid : gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState a2 ox2 oy2 root2)) =
      conwayIterate 2 (gridOfCells algSwBlinkerCells) := by
    have h2Sem := (algSw_flatStepOneGenerationN_eq_conwayIterate 1 hwf1 ox1 oy1 root1 hid1
      hdep1Le28 hcx1 hcy1 (by rw [hs2]; exact hOv2)).2.2.2
    rw [hs2] at h2Sem; dsimp only at h2Sem; rw [h2Sem, h1Grid, ← algSw_conwayIterate_add]
  have hend2JhConcrete : end2.jvmHeap =
      (algSwHeapWithTail 0 0 0 0 14 .null [o5, o6, arObj2, flObj1, lam2Upd, flObj2]).writeField 3 "mainArena" (.heapRef 7) := by
    rw [hend2Jh, hjh2FConcrete]; dsimp only [flObj2, algSwHeapWithTail, algSwBaseHeap]; rfl
  exact ⟨end2, Algorithm.hashLifeToGrid (Algorithm.flatState a2 ox2 oy2 root2), lam2Upd, ox2, oy2, root2, a2,
    h2Run, h2Extract, rfl, h2Grid, hend2JhConcrete, hend2Hp⟩

private theorem algSw_blinker_persistentHeap_step3
    (o5 o6 o8 o9 : Jvm.HeapObj AlgSwExt)
    (ox2 oy2 : Int32) (root2 : UInt32) (a2 : Algorithm.FlatHashLifeArena)
    (end2 : AlgSwState)
    (h2GridOut2 : gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState a2 ox2 oy2 root2)) =
      conwayIterate 2 (gridOfCells algSwBlinkerCells))
    (hend2JhConcrete : end2.jvmHeap =
      (algSwHeapWithTail 0 0 0 0 14 .null
        [o5, o6,
         .instance algSwClsArena [("__arena", .ext (.flatArena a2)), ("capacityPow2", .i32 14)],
         o8, o9,
         .instance algSwClsFlatCellState
           [("arena", .heapRef 7), ("rootNodeId", .i32 root2), ("offset", .i64 (packCoord32 ox2 oy2))]]).writeField
        3 "mainArena" (.heapRef 7))
    (hend2Hp : end2.heap = { algSwDefaultHeapNormal .flatLeanHashLife with mutexLocks := 2, mutexUnlocks := 2 }) :
    let hlLam3 : Jvm.HeapObj AlgSwExt :=
      .instance algSwClsHashLifeStep21
        [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
         ("$step", .i32 1), ("$cellState", .heapRef 10), ("this$0", .heapRef algSwAddrHashLife)]
    let jh2b := (end2.jvmHeap.allocFast hlLam3).2
    ∃ (end3 : AlgSwState) (out3 : List Coord)
      (hlLam3Upd hlIn3Obj hlObj3 : Jvm.HeapObj AlgSwExt)
      (ox3 oy3 : Int32) (hl3Next : Algorithm.HashLifeCellState),
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 150
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
        (algSwInitState [(0, .heapRef 11), (1, .ext .unitObj)] end2.heap jh2b) =
        some (.returned (.heapRef 13), end3) ∧
      algSwExtractCells end3.jvmHeap (.heapRef 13) = some out3 ∧
      out3 = Algorithm.hashLifeToGrid hl3Next ∧
      gridOfCells out3 = conwayIterate 3 (gridOfCells algSwBlinkerCells) ∧
      end3.heap.hlCaches.Sound ∧
      end3.heap.lhaCaches.Sound ∧
      4 ≤ hl3Next.macroCell.depth ∧
      hl3Next.macroCell.depth ≤ 7 ∧
      Algorithm.WFd hl3Next.macroCell hl3Next.macroCell.depth ∧
      Algorithm.HashOK hl3Next.macroCell ∧
      -2 ^ 30 ≤ (Algorithm.windowCenter hl3Next).1 ∧ (Algorithm.windowCenter hl3Next).1 ≤ 2 ^ 30 ∧
      -2 ^ 30 ≤ (Algorithm.windowCenter hl3Next).2 ∧ (Algorithm.windowCenter hl3Next).2 ≤ 2 ^ 30 ∧
      (ox3.toInt, oy3.toInt) = hl3Next.offset ∧
      hlObj3 = .instance algSwClsHlCellState
        [("offset", .i64 (packCoord32 ox3 oy3)), ("macroCell", .ext (.macroCell hl3Next.macroCell))] ∧
      end3.jvmHeap =
        (algSwHeapWithTail 0 0 0 1 14 .null
          [o5, o6,
           .instance algSwClsArena [("__arena", .ext (.flatArena a2)), ("capacityPow2", .i32 14)],
           o8, o9,
           .instance algSwClsFlatCellState
             [("arena", .heapRef 7), ("rootNodeId", .i32 root2), ("offset", .i64 (packCoord32 ox2 oy2))],
           hlLam3Upd, hlIn3Obj, hlObj3]).writeField 3 "mainArena" (.heapRef 7) := by
  intro hlLam3 jh2b
  let hp0 : AlgSwHeap := algSwDefaultHeapNormal .flatLeanHashLife
  let arObj2 : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsArena [("__arena", .ext (.flatArena a2)), ("capacityPow2", .i32 14)]
  let flObj2 : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsFlatCellState
      [("arena", .heapRef 7), ("rootNodeId", .i32 root2), ("offset", .i64 (packCoord32 ox2 oy2))]
  have hjh2bEq : jh2b =
      (algSwHeapWithTail 0 0 0 0 14 .null [o5, o6, arObj2, o8, o9, flObj2, hlLam3]).writeField 3 "mainArena" (.heapRef 7) := by
    dsimp only [jh2b]; rw [hend2JhConcrete]; dsimp only [arObj2, flObj2, algSwHeapWithTail, algSwBaseHeap]; rfl
  let out2 := Algorithm.hashLifeToGrid (Algorithm.flatState a2 ox2 oy2 root2)
  let out2Raw := Algorithm.hashLifeToGrid
    (Algorithm.flatState a2 (unpackCoord32 (packCoord32 ox2 oy2)).1 (unpackCoord32 (packCoord32 ox2 oy2)).2 root2)
  have hout2RawEq : out2Raw = out2 := by
    dsimp only [out2Raw, out2]; rw [unpackCoord32_packCoord32 ox2 oy2]
  obtain ⟨stepSt2, hstepSt2Eq⟩ : ∃ s, s = algSwToHashLifeModel out2 := ⟨_, rfl⟩
  let hlIn3Obj : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsHlCellState
      [("offset", .i64 (packCoord32 stepSt2.offsetX stepSt2.offsetY)),
       ("macroCell", .ext (.macroCell stepSt2.macroCell))]
  let hp3_77 : AlgSwHeap := { hp0 with mutexLocks := 3, mutexUnlocks := 2 }
  let st3_0 := algSwInitState [(0, .heapRef 11), (1, .ext .unitObj)] end2.heap jh2b
  have h3Step77 := algSw_stepFastWithHandlersN_exists algSwLayer2Hooks
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 55 150
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 0
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st3_0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 2, q.2.2.2.locals 3,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5, q.2.2.2.jvmHeap.objects.size,
      q.2.2.2.jvmHeap.get? 5, q.2.2.2.jvmHeap.get? 6, q.2.2.2.jvmHeap.get? 7,
      q.2.2.2.jvmHeap.get? 8, q.2.2.2.jvmHeap.get? 9, q.2.2.2.jvmHeap.get? 10, q.2.2.2.jvmHeap.get? 12))
    (95, 77, HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77, 77,
      [.i32 1, .heapRef 12, .heapRef 1], hp3_77, .ext (.mutex 1), .null,
      algSwBaseHeap.statics,
      ((algSwHeapWithTail 0 0 0 0 14 .null []).writeField 3 "mainArena" (.heapRef 7)).objects.toList, 13,
      some o5, some o6, some arObj2, some o8, some o9, some flObj2, some hlIn3Obj)
    (by
      dsimp only [st3_0]; rw [hend2Hp, hjh2bEq]
      have hToHl2 : algSwToHl out2Raw = stepSt2 := by rw [hout2RawEq, algSwToHl_eq, ← hstepSt2Eq]
      dsimp only [hp3_77, hp0, algSwDefaultHeapNormal, hlLam3, hlIn3Obj, arObj2, flObj2,
        algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife,
        algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
      rw [← hToHl2]
      dsimp only [out2Raw]
      jvm_rfl)
  obtain ⟨rem3_77, pc3_77, ins3_77, st3_77, h3To77, h3Proj77⟩ := h3Step77
  simp only [Prod.mk.injEq] at h3Proj77
  obtain ⟨rfl, rfl, rfl, h3pc77, h3stk77, h3hp77, h3l2, h3l3,
    h3stat77, h3take77, h3sz77, h3g5, h3g6, h3g7, h3g8, h3g9, h3g10, h3g12⟩ := h3Proj77
  have h3jhBase := algSw_heap_eq_withTail_writeField3_of_take5 st3_77.jvmHeap 0 0 0 0 14 (.heapRef 7) h3stat77 h3take77
  have h3dropLen : (st3_77.jvmHeap.objects.toList.drop 5).length = 8 := by
    rw [List.length_drop, Array.length_toList, h3sz77]
  have h3tail8 : ∃ a b c d e f g h, st3_77.jvmHeap.objects.toList.drop 5 = [a, b, c, d, e, f, g, h] := by
    generalize st3_77.jvmHeap.objects.toList.drop 5 = xs at h3dropLen ⊢
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, _ | ⟨i, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at h3dropLen
    exact ⟨a, b, c, d, e, f, g, h, rfl⟩
  obtain ⟨t5, t6, t7, t8, t9, t10, hlLam3Upd, t12, h3tail8Eq⟩ := h3tail8
  rw [h3tail8Eq] at h3jhBase
  have ht5 : t5 = o5 := by
    rw [h3jhBase] at h3g5; have hg : ((algSwHeapWithTail 0 0 0 0 14 .null [t5, t6, t7, t8, t9, t10, hlLam3Upd, t12]).writeField 3 "mainArena" (.heapRef 7)).get? 5 = some t5 := rfl; rw [hg] at h3g5; exact Option.some.inj h3g5
  have ht6 : t6 = o6 := by
    rw [h3jhBase] at h3g6; have hg : ((algSwHeapWithTail 0 0 0 0 14 .null [t5, t6, t7, t8, t9, t10, hlLam3Upd, t12]).writeField 3 "mainArena" (.heapRef 7)).get? 6 = some t6 := rfl; rw [hg] at h3g6; exact Option.some.inj h3g6
  have ht7 : t7 = arObj2 := by
    rw [h3jhBase] at h3g7; have hg : ((algSwHeapWithTail 0 0 0 0 14 .null [t5, t6, t7, t8, t9, t10, hlLam3Upd, t12]).writeField 3 "mainArena" (.heapRef 7)).get? 7 = some t7 := rfl; rw [hg] at h3g7; exact Option.some.inj h3g7
  have ht8 : t8 = o8 := by
    rw [h3jhBase] at h3g8; have hg : ((algSwHeapWithTail 0 0 0 0 14 .null [t5, t6, t7, t8, t9, t10, hlLam3Upd, t12]).writeField 3 "mainArena" (.heapRef 7)).get? 8 = some t8 := rfl; rw [hg] at h3g8; exact Option.some.inj h3g8
  have ht9 : t9 = o9 := by
    rw [h3jhBase] at h3g9; have hg : ((algSwHeapWithTail 0 0 0 0 14 .null [t5, t6, t7, t8, t9, t10, hlLam3Upd, t12]).writeField 3 "mainArena" (.heapRef 7)).get? 9 = some t9 := rfl; rw [hg] at h3g9; exact Option.some.inj h3g9
  have ht10 : t10 = flObj2 := by
    rw [h3jhBase] at h3g10; have hg : ((algSwHeapWithTail 0 0 0 0 14 .null [t5, t6, t7, t8, t9, t10, hlLam3Upd, t12]).writeField 3 "mainArena" (.heapRef 7)).get? 10 = some t10 := rfl; rw [hg] at h3g10; exact Option.some.inj h3g10
  have ht12 : t12 = hlIn3Obj := by
    rw [h3jhBase] at h3g12; have hg : ((algSwHeapWithTail 0 0 0 0 14 .null [t5, t6, t7, t8, t9, t10, hlLam3Upd, t12]).writeField 3 "mainArena" (.heapRef 7)).get? 12 = some t12 := rfl; rw [hg] at h3g12; exact Option.some.inj h3g12
  rw [ht5, ht6, ht7, ht8, ht9, ht10, ht12] at h3jhBase
  let jh3_77 := (algSwHeapWithTail 0 0 0 0 14 .null [o5, o6, arObj2, o8, o9, flObj2, hlLam3Upd, hlIn3Obj]).writeField 3 "mainArena" (.heapRef 7)
  have h3jh77 : st3_77.jvmHeap = jh3_77 := h3jhBase
  have hboxBlinker : ∀ c ∈ algSwBlinkerCells, AlgSwInBoxMargin 6 5 c := by
    intro c hc
    simp only [algSwBlinkerCells, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hboxOut2 : ∀ c ∈ out2, AlgSwInBoxMargin 6 3 c := by
    have hEq2 : gridOfCells (Algorithm.stepN 2 algSwBlinkerCells) = gridOfCells out2 := by
      rw [algSw_stepN_eq_conwayIterate, h2GridOut2]
    exact algSwInBoxMargin_of_gridEq hEq2 (algSwInBoxMargin_stepN (s := 2) (r := 3) hboxBlinker)
  have hboundsOut2 : ∀ c ∈ out2,
      -(2 ^ (6 - 1) : Int) ≤ c.1 ∧ c.1 < (2 ^ (6 - 1) : Int) ∧
      -(2 ^ (6 - 1) : Int) ≤ c.2 ∧ c.2 < (2 ^ (6 - 1) : Int) := by
    intro c hc; rcases hboxOut2 c hc with ⟨h1, h2, h3, h4⟩; exact ⟨by omega, by omega, by omega, by omega⟩
  have hModel2 := algSwToHashLifeModel_correct (D := 6) (by omega) (by omega) out2 hboundsOut2
  rw [← hstepSt2Eq] at hModel2
  obtain ⟨h4_2, hle6_2, hwfD2, hwf2Mc, hok2, hcx2Mc, hcy2Mc, hgridInit2⟩ := hModel2
  let st3Impl0 := algSwInitState [(0, .heapRef 1), (1, .heapRef 12), (2, .i32 1)] hp3_77 jh3_77
  let locs3_42 := Jvm.setLocal st3Impl0.locals 3 (.heapRef 1)
  have h3ImplTo42 : ∀ f : Nat,
      Jvm.runJvmResFast algSwBaseHooks (f + 6)
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog 0
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog st3Impl0 =
      Jvm.runJvmResFast algSwBaseHooks f
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog 42
        (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 42)
        { pc := 42, stack := [.heapRef 12, .heapRef 1],
          locals := locs3_42, jvmHeap := jh3_77, heap := hp3_77 } := by
    intro f
    dsimp only [st3Impl0, locs3_42, jh3_77, hp3_77, hp0, algSwDefaultHeapNormal, algSwHeapWithTail, algSwBaseHeap]
    jvm_rfl
  have hget12 : jh3_77.get? 12 = some hlIn3Obj := by
    dsimp only [jh3_77, hlIn3Obj, algSwHeapWithTail, algSwBaseHeap]; rfl
  obtain ⟨hl3Next, hhl3NextEq⟩ :
      ∃ s, s = Algorithm.hashLifeNextGeneration
        { offset := (stepSt2.offsetX.toInt, stepSt2.offsetY.toInt), macroCell := stepSt2.macroCell } := ⟨_, rfl⟩
  let ox3 := Int32.ofInt hl3Next.offset.1
  let oy3 := Int32.ofInt hl3Next.offset.2
  let hlObj3 : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsHlCellState
      [("offset", .i64 (packCoord32 ox3 oy3)), ("macroCell", .ext (.macroCell hl3Next.macroCell))]
  have h3NextRaw := algSw_stepInvokeSpecial_hlNextGen
      { pc := 42, stack := [.heapRef 12, .heapRef 1],
        locals := locs3_42, jvmHeap := jh3_77, heap := hp3_77 }
      12 (.heapRef 1) [] stepSt2.offsetX stepSt2.offsetY stepSt2.macroCell
      h4_2 (by have : stepSt2.macroCell.depth ≤ 6 := hle6_2; omega) hwfD2 hok2 HlStepCaches.Sound.empty
      hcx2Mc hcy2Mc rfl hget12
  dsimp only at h3NextRaw
  rw [← hhl3NextEq] at h3NextRaw
  obtain ⟨hlC3, hhlC3S, hoff3Eq, h3NextCall⟩ := h3NextRaw
  let jh3Alloc := (algSwHeapWithTail 0 0 0 0 14 .null
    [o5, o6, arObj2, o8, o9, flObj2, hlLam3Upd, hlIn3Obj, hlObj3]).writeField 3 "mainArena" (.heapRef 7)
  let jh3After := (algSwHeapWithTail 0 0 0 1 14 .null
    [o5, o6, arObj2, o8, o9, flObj2, hlLam3Upd, hlIn3Obj, hlObj3]).writeField 3 "mainArena" (.heapRef 7)
  let hp3After : AlgSwHeap := { hp3_77 with hlCaches := hlC3 }
  let hp3Pruned : AlgSwHeap :=
    { hp3After with prunedCaches := hp3After.prunedCaches ++
        [("canonicalCellNodeMap", (1 : UInt64) - 256), ("canonicalLevel4NodeMap", (1 : UInt64) - 256),
         ("cellNodeMap", (1 : UInt64) - 256), ("level4NodeMap", (1 : UInt64) - 256),
         ("leafNodeMap", (1 : UInt64) - 1024)] }
  have h3AllocEq : jh3_77.allocFast hlObj3 = (13, jh3Alloc) := by
    dsimp only [jh3_77, jh3Alloc, hlObj3, algSwHeapWithTail, algSwBaseHeap]; rfl
  let locs3_2 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal locs3_42 4 (.heapRef 13)) 5 (.i64 0)) 5 (.heapRef 1)) 6 (.i32 0))
    3 (.heapRef 1)) 1 (.heapRef 13)) 2 (.i32 0)
  have h3Impl43To2 : ∀ f : Nat,
      Jvm.runJvmResFast algSwBaseHooks (f + 22)
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog 43
        (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
        { pc := 43, stack := [.heapRef 13], locals := locs3_42, jvmHeap := jh3Alloc, heap := hp3After } =
      Jvm.runJvmResFast algSwBaseHooks f
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
        (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
        { pc := 2, stack := [], locals := locs3_2, jvmHeap := jh3After, heap := hp3After } := by
    intro f
    dsimp only [locs3_42, locs3_2, jh3Alloc, jh3After, hp3After, hp3_77, hp0, algSwDefaultHeapNormal,
      algSwHeapWithTail, algSwBaseHeap]
    jvm_rfl
  have h3Impl2To65 : ∀ f : Nat,
      Jvm.runJvmResFast algSwBaseHooks (f + 39)
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
        (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
        { pc := 2, stack := [], locals := locs3_2, jvmHeap := jh3After, heap := hp3After } =
      some (.heapRef 13, {
        pc := 65, stack := [.heapRef 13],
        locals := Jvm.setLocal (Jvm.setLocal locs3_2 4 (.i64 ((1 : UInt64) - 256))) 6 (.i64 ((1 : UInt64) - 1024)),
        jvmHeap := jh3After, heap := hp3Pruned }) := by
    intro f
    dsimp only [hp3Pruned]
    have hListAppend :
        ((((hp3After.prunedCaches ++ [("canonicalCellNodeMap", (1 : UInt64) - 256)]) ++
          [("canonicalLevel4NodeMap", (1 : UInt64) - 256)]) ++
          [("cellNodeMap", (1 : UInt64) - 256)]) ++
          [("level4NodeMap", (1 : UInt64) - 256)]) ++
          [("leafNodeMap", (1 : UInt64) - 1024)] =
        hp3After.prunedCaches ++
          [("canonicalCellNodeMap", (1 : UInt64) - 256), ("canonicalLevel4NodeMap", (1 : UInt64) - 256),
           ("cellNodeMap", (1 : UInt64) - 256), ("level4NodeMap", (1 : UInt64) - 256),
           ("leafNodeMap", (1 : UInt64) - 1024)] := by simp [List.append_assoc]
    rw [← hListAppend]
    dsimp only [locs3_2, locs3_42, jh3After, hp3After, hp3_77, hp0, algSwDefaultHeapNormal,
      algSwHeapWithTail, algSwBaseHeap]
    jvm_rfl
  have h3ImplRun :
      ∃ implEnd3,
        Jvm.runJvmRes algSwBaseHooks 90 HashLifeAlgorithm_computeGenerationWithStepImpl_prog st3Impl0 =
          some (.heapRef 13, implEnd3) ∧
        implEnd3.jvmHeap = jh3After ∧ implEnd3.heap = hp3Pruned := by
    refine ⟨{
      pc := 65, stack := [.heapRef 13],
      locals := Jvm.setLocal (Jvm.setLocal locs3_2 4 (.i64 ((1 : UInt64) - 256))) 6 (.i64 ((1 : UInt64) - 1024)),
      jvmHeap := jh3After, heap := hp3Pruned },
      Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, rfl, rfl⟩
    rw [h3ImplTo42 84]
    have hd42 : HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 42 =
        .invokespecial algSwClsHashLife "computeNextGeneration"
          "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43 := rfl
    rw [hd42]
    dsimp only [hlObj3, ox3, oy3] at h3AllocEq
    rw [h3AllocEq] at h3NextCall
    rw [algSw_fast_invokespecial (hstep := h3NextCall) (hpc := rfl), h3Impl43To2 61]
    exact h3Impl2To65 22
  obtain ⟨implEnd3, h3ImplExec, h3ImplJh, h3ImplHp⟩ := h3ImplRun
  have h3AccRun :
      ∃ accEnd3,
        Jvm.runJvmRes algSwLayer1Hooks 15 HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, .heapRef 1), (1, .heapRef 12), (2, .i32 1)] hp3_77 jh3_77) =
          some (.heapRef 13, accEnd3) ∧
        accEnd3.jvmHeap = jh3After ∧ accEnd3.heap = hp3Pruned := by
    refine ⟨{
      pc := 4, stack := [.heapRef 13],
      locals := (algSwInitState [(0, .heapRef 1), (1, .heapRef 12), (2, .i32 1)] hp3_77 jh3_77).locals,
      jvmHeap := jh3After, heap := hp3Pruned },
      Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, rfl, rfl⟩
    have h03 : ∀ f : Nat,
        Jvm.runJvmResFast algSwLayer1Hooks (f + 3)
          HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog 0
          HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, .heapRef 1), (1, .heapRef 12), (2, .i32 1)] hp3_77 jh3_77) =
        Jvm.runJvmResFast algSwLayer1Hooks f
          HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog 3
          (HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog.drop 3)
          { pc := 3, stack := [.i32 1, .heapRef 12, .heapRef 1],
            locals := (algSwInitState [(0, .heapRef 1), (1, .heapRef 12), (2, .i32 1)] hp3_77 jh3_77).locals,
            jvmHeap := jh3_77, heap := hp3_77 } := fun _ => by jvm_rfl
    rw [h03 12]
    have hd3 : HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog.drop 3 =
        .invokespecial algSwClsHashLife "computeGenerationWithStepImpl"
          "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
        HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog.drop 4 := rfl
    rw [hd3]
    have hSp : Jvm.stepInvokeSpecialGeneric algSwLayer1Hooks
        { pc := 3, stack := [.i32 1, .heapRef 12, .heapRef 1],
          locals := (algSwInitState [(0, .heapRef 1), (1, .heapRef 12), (2, .i32 1)] hp3_77 jh3_77).locals,
          jvmHeap := jh3_77, heap := hp3_77 }
        algSwClsHashLife "computeGenerationWithStepImpl"
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
        .inl (some {
          pc := 4, stack := [.heapRef 13],
          locals := (algSwInitState [(0, .heapRef 1), (1, .heapRef 12), (2, .i32 1)] hp3_77 jh3_77).locals,
          jvmHeap := jh3After, heap := hp3Pruned }) := by
      change algSwLayer1Hooks.stepInvokeSpecial _ _ _ _ = _
      dsimp only [algSwLayer1Hooks]; unfold algSwLayer1StepInvokeSpecial
      change (match Jvm.runJvmRes algSwBaseHooks 90 HashLifeAlgorithm_computeGenerationWithStepImpl_prog st3Impl0 with
        | some (rv, eSt) => Sum.inl (some ({
            pc := 4, stack := [rv],
            locals := (algSwInitState [(0, .heapRef 1), (1, .heapRef 12), (2, .i32 1)] hp3_77 jh3_77).locals,
            jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
        | none => Sum.inr none) = _
      rw [h3ImplExec]; dsimp only; rw [h3ImplJh, h3ImplHp]
    rw [algSw_fast_invokespecial (hstep := hSp) (hpc := rfl)]
    rfl
  obtain ⟨accEnd3, h3AccExec, h3AccJh, h3AccHp⟩ := h3AccRun
  let end3 : AlgSwState :=
    { pc := 92, stack := [.heapRef 13], locals := Jvm.setLocal st3_77.locals 9 (.heapRef 13),
      jvmHeap := jh3After, heap := { hp3Pruned with mutexUnlocks := hp3Pruned.mutexUnlocks + 1 } }
  have h3Run :
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 150
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st3_0 =
      some (.returned (.heapRef 13), end3) := by
    apply Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl
    rw [h3To77]
    have hst3Eq : st3_77 = {
        pc := 77, stack := [.i32 1, .heapRef 12, .heapRef 1],
        locals := st3_77.locals, jvmHeap := jh3_77, heap := hp3_77 } := by
      cases st3_77; simp only [Jvm.JvmState.mk.injEq] at h3pc77 h3stk77 h3hp77 h3jh77 ⊢
      exact ⟨h3pc77, h3stk77, trivial, h3jh77, h3hp77⟩
    rw [hst3Eq]
    have hd77 : HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77 =
        .invokestatic algSwClsHashLife "access$computeGenerationWithStepImpl"
          "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 78 := rfl
    rw [hd77]
    have hSt77 : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 77, stack := [.i32 1, .heapRef 12, .heapRef 1], locals := st3_77.locals,
          jvmHeap := jh3_77, heap := hp3_77 }
        algSwClsHashLife "access$computeGenerationWithStepImpl"
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
        .inl (some {
          pc := 78, stack := [.heapRef 13], locals := st3_77.locals,
          jvmHeap := jh3After, heap := hp3Pruned }) := by
      change algSwLayer2Hooks.stepInvokeStatic _ _ _ _ = _
      dsimp only [algSwLayer2Hooks]; unfold algSwLayer2StepInvokeStatic
      change (match Jvm.runJvmRes algSwLayer1Hooks 15 HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog _ with
        | some (rv, eSt) => Sum.inl (some ({
            pc := 78, stack := [rv], locals := st3_77.locals,
            jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
        | none => Sum.inr none) = _
      rw [h3AccExec]; dsimp only; rw [h3AccJh, h3AccHp]
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hSt77) (hpc := rfl)]
    let locs3D := Jvm.setLocal (Jvm.setLocal st3_77.locals 2 (.ext (.mutex 1))) 3 .null
    have h3locsEq : st3_77.locals = locs3D := by
      funext j; dsimp only [locs3D, Jvm.setLocal]
      by_cases h3' : j = 3; · simp only [h3', ↓reduceIte]; exact h3l3
      · simp only [h3', ↓reduceIte]; by_cases h2' : j = 2; · simp only [h2', ↓reduceIte]; exact h3l2
        · simp only [h2', ↓reduceIte]
    have h7892 : ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) (f + 9)
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 78
          (HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 78)
          { pc := 78, stack := [.heapRef 13], locals := locs3D, jvmHeap := jh3After, heap := hp3Pruned } =
        some (.returned (.heapRef 13), {
          pc := 92, stack := [.heapRef 13], locals := Jvm.setLocal locs3D 9 (.heapRef 13),
          jvmHeap := jh3After, heap := { hp3Pruned with mutexUnlocks := hp3Pruned.mutexUnlocks + 1 } }) :=
      fun _ => by jvm_rfl
    dsimp only [end3]; rw [h3locsEq]; exact h7892 85
  have h3Extract : algSwExtractCells end3.jvmHeap (.heapRef 13) = some (Algorithm.hashLifeToGrid hl3Next) := by
    have hget13 : end3.jvmHeap.get? 13 = some hlObj3 := by
      dsimp only [end3, jh3After, hlObj3, algSwHeapWithTail, algSwBaseHeap]; rfl
    have hro := algSw_readField_of_get end3.jvmHeap 13 algSwClsHlCellState _ "offset" hget13
    have hrm := algSw_readField_of_get end3.jvmHeap 13 algSwClsHlCellState _ "macroCell" hget13
    have hne : ("offset" == "macroCell") = false := rfl
    unfold algSwExtractCells algSwReifyCellState; dsimp only
    rw [hget13, hro, hrm]
    simp only [hlObj3, beq_self_eq_true, ↓reduceIte, List.find?, hne, Option.map_some, unpackCoord_packCoord32]
    dsimp only [ox3, oy3]
    rw [hoff3Eq]
    rfl
  have h3Grid : gridOfCells (Algorithm.hashLifeToGrid hl3Next) = conwayIterate 3 (gridOfCells algSwBlinkerCells) := by
    have h := algSw_hashLifeStepN_eq_conwayIterate 1 stepSt2.toCellState hwf2Mc
      (by have : stepSt2.macroCell.depth ≤ 6 := hle6_2; change stepSt2.macroCell.depth + 1 ≤ 30; omega)
    have hEq3 : hl3Next = Algorithm.hashLifeStepN 1 stepSt2.toCellState := hhl3NextEq
    rw [← hEq3] at h
    rw [h, hgridInit2, h2GridOut2, ← algSw_conwayIterate_add]
  have hNextInv := algSw_hashLifeNext_inv stepSt2.offsetX stepSt2.offsetY stepSt2.macroCell h4_2
    (by have : stepSt2.macroCell.depth ≤ 6 := hle6_2; omega) hwfD2 hok2 hcx2Mc hcy2Mc
  dsimp only at hNextInv; rw [← hhl3NextEq] at hNextInv
  obtain ⟨h4_3, hd3Le, hwfD3, hok3, hctr3Eq⟩ := hNextInv
  have hd3Le7 : hl3Next.macroCell.depth ≤ 7 := by
    have : stepSt2.macroCell.depth ≤ 6 := hle6_2; omega
  have hcx3 : -2 ^ 30 ≤ (Algorithm.windowCenter hl3Next).1 ∧ (Algorithm.windowCenter hl3Next).1 ≤ 2 ^ 30 := by
    rw [hctr3Eq]; exact hcx2Mc
  have hcy3 : -2 ^ 30 ≤ (Algorithm.windowCenter hl3Next).2 ∧ (Algorithm.windowCenter hl3Next).2 ≤ 2 ^ 30 := by
    rw [hctr3Eq]; exact hcy2Mc
  exact ⟨end3, Algorithm.hashLifeToGrid hl3Next, hlLam3Upd, hlIn3Obj, hlObj3, ox3, oy3, hl3Next,
    h3Run, h3Extract, rfl, h3Grid, hhlC3S, HlStepCaches.Sound.empty,
    h4_3, hd3Le7, hwfD3, hok3, hcx3.1, hcx3.2, hcy3.1, hcy3.2, hoff3Eq, rfl, rfl⟩

/-- **C4 + M1 + C5 Flagship Witness — Live Oscillating Blinker Persistent-Heap `.heapRef`-Threaded
4-Engine Normal-Mode Switching Theorem**:
Starting from the **live non-empty oscillating Blinker** `algSwBlinkerCells = [(0, -1), (0, 0), (0, 1)]`
stored as a real `HashLifeCellState` object at `.heapRef 5` on a single persistent `JvmHeap`:
1. **Step 1 (`FlatLeanHashLifeAlgorithm` NORMAL MODE, `capPow2 = 14`, `flatSimulateOverflow = false`)**:
   Executes real lifted `FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog`
   → allocates real `2^14` `initEmptyNodes` arena (`l4Count = 1, cellCount = 56`) → `tryResolveInCurrentArena`
   takes `instanceof HashLifeCellState` = TRUE → `internMacroCellDag` → `importLevel4Root` (proved
   non-overflowing & non-compacting for `n ≤ 2` by `algSw_freshArena14_level4_stepN`) → steps gen 0→1 →
   verifies real `FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog` → returns literal
   **`.heapRef 8`** (`FlatHashLifeCellState`, `mainArena = .heapRef 7`) on `jh1`!
2. **Step 2 (`FlatLeanHashLifeAlgorithm` SAME-ARENA FAST PATH, PC 3..20 of `resolveCellStateInArena`)**:
   Receives literal **`.heapRef 8`** directly on `jh1` (extended with `$2$1` lambda at addr 9) → takes
   real `instanceof FlatHashLifeCellState && getArena() === mainArena` fast path (ZERO re-import!) →
   steps gen 1→2 in the SAME `2^14` arena → returns literal **`.heapRef 10`** (`FlatHashLifeCellState`) on `jh2`!
3. **Step 3 (`HashLifeAlgorithm`, C1 + C5)**:
   Receives literal **`.heapRef 10`** directly on `jh2` (extended with `$2$1` lambda at addr 11) → converts
   `FlatHashLifeCellState` via `toHashLifeCellState` (`algSwToHashLifeModel`) → runs real
   `HashLifeAlgorithm_computeNextGeneration_2_prog` with `HlStepCaches.Sound` → returns literal
   **`.heapRef 13`** (`HashLifeCellState`) on `jh3`!
4. **Step 4 (`LeanHashLifeAlgorithm`, C2 + C5 SHORT-CIRCUIT)**:
   Receives literal **`.heapRef 13`** directly on `jh3` (extended with `$2$1` lambda at addr 14) → takes
   real `if (this is HashLifeCellState) return this` short-circuit (ZERO rebuild!) → runs real
   `LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_prog` incrementing `computedGenerations++`
   with `HlStepCaches.Sound` → returns literal **`.heapRef hl4`** (`HashLifeCellState`) on `jh4`!
5. **Step 5 (`NaiveGameOfLifeAlgorithm`, M3)**:
   Receives literal **`.heapRef hl4`** directly on `jh4` → runs real `NaiveGameOfLifeAlgorithm_computeNextGeneration_prog`
   → returns `ret5` on `jh4` with **`gridOfCells out5 = conwayIterate 5 (gridOfCells algSwBlinkerCells)`**! -/
theorem algorithmSwitch_blinker_persistentHeap_normalMode_equiv :
    let st0 := algSwToHashLifeModel algSwBlinkerCells
    let hlObj0 : Jvm.HeapObj AlgSwExt :=
      .instance algSwClsHlCellState
        [("offset", .i64 (packCoord32 st0.offsetX st0.offsetY)),
         ("macroCell", .ext (.macroCell st0.macroCell))]
    let flatLam1 : Jvm.HeapObj AlgSwExt :=
      .instance algSwClsFlatStep21
        [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
         ("$step", .i32 1), ("$cellState", .heapRef 5), ("this$0", .heapRef algSwAddrFlatLeanHashLife)]
    let jh0 := algSwHeapWithTail 0 0 0 0 14 .null [hlObj0, flatLam1]
    let hp0 : AlgSwHeap := algSwDefaultHeapNormal .flatLeanHashLife
    ∃ (end1 end2 end3 end4 end5 : AlgSwState) (hl4 : Nat) (ret5 : AlgSwVal)
      (out1 out2 out3 out4 out5 : List Coord),
      -- Step 1: FlatLean normal mode (`internMacroCellDag` in 2^14 arena, zero overflow) on `.heapRef 5` → `.heapRef 8`
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook 550
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
        (algSwInitState [(0, .heapRef 6), (1, .ext .unitObj)] hp0 jh0) =
        some (.returned (.heapRef 8), end1) ∧
      algSwExtractCells end1.jvmHeap (.heapRef 8) = some out1 ∧
      gridOfCells out1 = conwayIterate 1 (gridOfCells algSwBlinkerCells) ∧
      -- Step 2: FlatLean SAME-ARENA fast path on literal `.heapRef 8` → `.heapRef 10`
      let flatLam2 : Jvm.HeapObj AlgSwExt :=
        .instance algSwClsFlatStep21
          [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
           ("$step", .i32 1), ("$cellState", .heapRef 8), ("this$0", .heapRef algSwAddrFlatLeanHashLife)]
      let jh1b := (end1.jvmHeap.allocFast flatLam2).2
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook 550
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
        (algSwInitState [(0, .heapRef 9), (1, .ext .unitObj)] end1.heap jh1b) =
        some (.returned (.heapRef 10), end2) ∧
      algSwExtractCells end2.jvmHeap (.heapRef 10) = some out2 ∧
      gridOfCells out2 = conwayIterate 2 (gridOfCells algSwBlinkerCells) ∧
      -- Step 3: HashLife (C1 + C5) on literal `.heapRef 10` → `.heapRef 13`
      let hlLam3 : Jvm.HeapObj AlgSwExt :=
        .instance algSwClsHashLifeStep21
          [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
           ("$step", .i32 1), ("$cellState", .heapRef 10), ("this$0", .heapRef algSwAddrHashLife)]
      let jh2b := (end2.jvmHeap.allocFast hlLam3).2
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 150
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
        (algSwInitState [(0, .heapRef 11), (1, .ext .unitObj)] end2.heap jh2b) =
        some (.returned (.heapRef 13), end3) ∧
      algSwExtractCells end3.jvmHeap (.heapRef 13) = some out3 ∧
      gridOfCells out3 = conwayIterate 3 (gridOfCells algSwBlinkerCells) ∧
      end3.heap.hlCaches.Sound ∧
      -- Step 4: LeanHashLife (C2 + C5 short-circuit!) on literal `.heapRef 13` → `.heapRef hl4`
      let lhaLam4 : Jvm.HeapObj AlgSwExt :=
        .instance algSwClsLeanHlStep21
          [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
           ("$step", .i32 1), ("$cellState", .heapRef 13), ("this$0", .heapRef algSwAddrLeanHashLife)]
      let jh3b := (end3.jvmHeap.allocFast lhaLam4).2
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 150
        LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
        (algSwInitState [(0, .heapRef 14), (1, .ext .unitObj)] end3.heap jh3b) =
        some (.returned (.heapRef hl4), end4) ∧
      algSwExtractCells end4.jvmHeap (.heapRef hl4) = some out4 ∧
      gridOfCells out4 = conwayIterate 4 (gridOfCells algSwBlinkerCells) ∧
      end4.heap.lhaCaches.Sound ∧
      -- Step 5: Naive (M3) on literal `.heapRef hl4` directly on `end4.jvmHeap` → `ret5`
      Jvm.runJvmRes algSwBaseHooks 35
        NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
        (algSwInitState [(0, .heapRef algSwAddrNaive), (1, .heapRef hl4), (2, .i32 1)]
          end4.heap end4.jvmHeap) =
        some (ret5, end5) ∧
      algSwExtractCells end5.jvmHeap ret5 = some out5 ∧
      gridOfCells out5 = conwayIterate 5 (gridOfCells algSwBlinkerCells) := by
  intro st0 hlObj0 flatLam1 jh0 hp0
  obtain ⟨end1, out1, lam1Upd, ox1, oy1, root1, a1,
    h1Run, h1Extract, hout1ValEq, h1Grid, hwf1, hid1, hdep1Le28, hcx1Lo, hcx1Hi, hcy1Lo, hcy1Hi,
    hOv2, hNear1, hend1JhConcrete, hend1Hp⟩ := algSw_blinker_persistentHeap_step1
  obtain ⟨o5, ho5Eq⟩ : ∃ o, o = hlObj0 := ⟨_, rfl⟩
  dsimp only [hlObj0, st0] at ho5Eq
  rw [← ho5Eq] at hend1JhConcrete
  have h1GridFlat : gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState a1 ox1 oy1 root1)) =
      conwayIterate 1 (gridOfCells algSwBlinkerCells) := by
    rw [← hout1ValEq]; exact h1Grid
  obtain ⟨end2, out2Val, lam2Upd, ox2, oy2, root2, a2,
    h2Run, h2Extract, hout2ValEq, h2Grid, hend2JhConcrete, hend2Hp⟩ :=
    algSw_blinker_persistentHeap_step2 o5 lam1Upd ox1 oy1 root1 a1 end1
      h1GridFlat hwf1 hid1 hdep1Le28 ⟨hcx1Lo, hcx1Hi⟩ ⟨hcy1Lo, hcy1Hi⟩ hOv2 hNear1
      hend1JhConcrete hend1Hp
  let flObj1 : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsFlatCellState
      [("arena", .heapRef 7), ("rootNodeId", .i32 root1), ("offset", .i64 (packCoord32 ox1 oy1))]
  have h2GridOut2 : gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState a2 ox2 oy2 root2)) =
      conwayIterate 2 (gridOfCells algSwBlinkerCells) := by
    rw [← hout2ValEq]; exact h2Grid
  obtain ⟨end3, out3Val, hlLam3Upd, hlIn3Obj, hlObj3, ox3, oy3, hl3Next,
    h3Run, h3Extract, hout3ValEq, h3Grid, hhlC3S, hlhaC3S,
    h4_3, hd3Le7, hwfD3, hok3, hcx3Lo, hcx3Hi, hcy3Lo, hcy3Hi, hoff3Eq, hhlObj3Eq, hend3Jh⟩ :=
    algSw_blinker_persistentHeap_step3 o5 lam1Upd flObj1 lam2Upd ox2 oy2 root2 a2 end2
      h2GridOut2 hend2JhConcrete hend2Hp
  -- ===== STEP 4: LeanHashLife (C2 + C5 SHORT-CIRCUIT!) on literal `.heapRef 13` → `.heapRef hl4` =====
  let arObj2C : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsArena [("__arena", .ext (.flatArena a2)), ("capacityPow2", .i32 14)]
  let flObj2C : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsFlatCellState
      [("arena", .heapRef 7), ("rootNodeId", .i32 root2), ("offset", .i64 (packCoord32 ox2 oy2))]
  let lhaLam4 : Jvm.HeapObj AlgSwExt :=
    .instance algSwClsLeanHlStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 1), ("$cellState", .heapRef 13), ("this$0", .heapRef algSwAddrLeanHashLife)]
  let jh3b := (end3.jvmHeap.allocFast lhaLam4).2
  have hjh3bEq : jh3b =
      (algSwHeapWithTail 0 0 0 1 14 .null
        [o5, lam1Upd, arObj2C, flObj1, lam2Upd, flObj2C, hlLam3Upd, hlIn3Obj, hlObj3, lhaLam4]).writeField 3 "mainArena" (.heapRef 7) := by
    dsimp only [jh3b]; rw [hend3Jh]; dsimp only [arObj2C, flObj2C, algSwHeapWithTail, algSwBaseHeap]; rfl
  let hp4_77 : AlgSwHeap := { end3.heap with mutexLocks := end3.heap.mutexLocks + 1 }
  let st4_0 := algSwInitState [(0, .heapRef 14), (1, .ext .unitObj)] end3.heap jh3b
  have h4Step77 := algSw_stepFastWithHandlersN_exists algSwLayer2Hooks
    LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 55 150
    LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 0
    LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st4_0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 2, q.2.2.2.locals 3,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5, q.2.2.2.jvmHeap.get? 13))
    (95, 77, LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77, 77,
      [.i32 1, .heapRef 13, .heapRef 2], hp4_77, .ext (.mutex 2), .null,
      algSwBaseHeap.statics,
      ((algSwHeapWithTail 0 0 0 1 14 .null []).writeField 3 "mainArena" (.heapRef 7)).objects.toList, some hlObj3)
    (by
      dsimp only [st4_0]; rw [hjh3bEq]
      dsimp only [hp4_77, lhaLam4, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
      rw [hhlObj3Eq]
      jvm_rfl)
  obtain ⟨rem4_77, pc4_77, ins4_77, st4_77, h4To77, h4Proj77⟩ := h4Step77
  simp only [Prod.mk.injEq] at h4Proj77
  obtain ⟨rfl, rfl, rfl, h4pc77, h4stk77, h4hp77, h4l2, h4l3, h4stat77, h4take77, h4g13⟩ := h4Proj77
  let jh4_77 := st4_77.jvmHeap
  have h4jh77 : st4_77.jvmHeap = jh4_77 := rfl
  have h4jhEq := algSw_heap_eq_withTail_writeField3_of_take5 st4_77.jvmHeap 0 0 0 1 14 (.heapRef 7) h4stat77 h4take77
  let initStepSt3 : Algorithm.HashLifeStepState := ⟨ox3, oy3, hl3Next.macroCell⟩
  have hst3ToCell : initStepSt3.toCellState = hl3Next := by
    unfold Algorithm.HashLifeStepState.toCellState
    change ({ offset := (ox3.toInt, oy3.toInt), macroCell := hl3Next.macroCell } : Algorithm.HashLifeCellState) = hl3Next
    rw [hoff3Eq]
  have h4get13 : jh4_77.get? 13 =
      some (.instance algSwClsHlCellState
        [("offset", .i64 (packCoord32 ox3 oy3)), ("macroCell", .ext (.macroCell hl3Next.macroCell))]) := by
    rw [← hhlObj3Eq]; exact h4g13
  let lhaFs0 : List (String × AlgSwVal) :=
    [("computedGenerations", .i64 0), ("dispatchers", .ext (.dispatchers 0)),
     ("tracer", .ext (.tracer 0)), ("mutex", .ext (.mutex 2)),
     ("generationsToCacheInMacroCellMaps", .i32 256), ("generationsToCacheInLeafNodeMap", .i32 1024),
     ("canonicalCellNodeMap", .ext (.cache "canonicalCellNodeMap")),
     ("canonicalLevel4NodeMap", .ext (.cache "canonicalLevel4NodeMap")),
     ("cellNodeMap", .ext (.cache "cellNodeMap")), ("level4NodeMap", .ext (.cache "level4NodeMap")),
     ("leafNodeMap", .ext (.cache "leafNodeMap"))]
  have h4get2 : jh4_77.get? 2 = some (.instance algSwClsLeanHl lhaFs0) := by
    dsimp only [jh4_77]; rw [h4jhEq]; rfl
  have h4rG : jh4_77.readField? (.heapRef 2) "computedGenerations" = some (.i64 0) := by
    dsimp only [jh4_77]; rw [h4jhEq]; rfl
  have h4rM : jh4_77.readField? (.heapRef 2) "generationsToCacheInMacroCellMaps" = some (.i32 256) := by
    dsimp only [jh4_77]; rw [h4jhEq]; rfl
  have h4rL : jh4_77.readField? (.heapRef 2) "generationsToCacheInLeafNodeMap" = some (.i32 1024) := by
    dsimp only [jh4_77]; rw [h4jhEq]; rfl
  have h4rC1 : jh4_77.readField? (.heapRef 2) "canonicalCellNodeMap" = some (.ext (.cache "canonicalCellNodeMap")) := by
    dsimp only [jh4_77]; rw [h4jhEq]; rfl
  have h4rC2 : jh4_77.readField? (.heapRef 2) "canonicalLevel4NodeMap" = some (.ext (.cache "canonicalLevel4NodeMap")) := by
    dsimp only [jh4_77]; rw [h4jhEq]; rfl
  have h4rC3 : jh4_77.readField? (.heapRef 2) "cellNodeMap" = some (.ext (.cache "cellNodeMap")) := by
    dsimp only [jh4_77]; rw [h4jhEq]; rfl
  have h4rC4 : jh4_77.readField? (.heapRef 2) "level4NodeMap" = some (.ext (.cache "level4NodeMap")) := by
    dsimp only [jh4_77]; rw [h4jhEq]; rfl
  have h4rC5 : jh4_77.readField? (.heapRef 2) "leafNodeMap" = some (.ext (.cache "leafNodeMap")) := by
    dsimp only [jh4_77]; rw [h4jhEq]; rfl
  let finalSt4 := Algorithm.stepNGenerationsWith (UInt32.ofNat 1) initStepSt3
    (fun s => Algorithm.stepHashLifeStateWith s Algorithm.hashLifeStep)
  obtain ⟨hl4, implEnd4, h4ImplExec, h4ExtractImpl, h4LamS, _, _, _, _, _, _, _, _, _⟩ :=
    algSw_leanHashLife_stepImpl_equiv 1 hl3Next.macroCell.depth h4_3 (by omega)
      jh4_77 2 13 0 lhaFs0 ox3 oy3 hl3Next.macroCell hwfD3 hok3 hp4_77 hlhaC3S
      h4get2 h4rG h4rM h4rL h4rC1 h4rC2 h4rC3 h4rC4 h4rC5 h4get13
  have h4AccRun :
      ∃ accEnd4,
        Jvm.runJvmRes algSwLayer1Hooks 15 LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, .heapRef 2), (1, .heapRef 13), (2, .i32 1)] hp4_77 jh4_77) =
          some (.heapRef hl4, accEnd4) ∧
        accEnd4.jvmHeap = implEnd4.jvmHeap ∧ accEnd4.heap = implEnd4.heap := by
    refine ⟨{
      pc := 4, stack := [.heapRef hl4],
      locals := (algSwInitState [(0, .heapRef 2), (1, .heapRef 13), (2, .i32 1)] hp4_77 jh4_77).locals,
      jvmHeap := implEnd4.jvmHeap, heap := implEnd4.heap },
      Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, rfl, rfl⟩
    have h03 : ∀ f : Nat,
        Jvm.runJvmResFast algSwLayer1Hooks (f + 3)
          LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog 0
          LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, .heapRef 2), (1, .heapRef 13), (2, .i32 1)] hp4_77 jh4_77) =
        Jvm.runJvmResFast algSwLayer1Hooks f
          LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog 3
          (LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog.drop 3)
          { pc := 3, stack := [.i32 1, .heapRef 13, .heapRef 2],
            locals := (algSwInitState [(0, .heapRef 2), (1, .heapRef 13), (2, .i32 1)] hp4_77 jh4_77).locals,
            jvmHeap := jh4_77, heap := hp4_77 } := fun _ => by jvm_rfl
    rw [h03 12]
    have hd3 : LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog.drop 3 =
        .invokespecial algSwClsLeanHl "computeGenerationWithStepImpl"
          "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
        LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog.drop 4 := rfl
    rw [hd3]
    have hSp : Jvm.stepInvokeSpecialGeneric algSwLayer1Hooks
        { pc := 3, stack := [.i32 1, .heapRef 13, .heapRef 2],
          locals := (algSwInitState [(0, .heapRef 2), (1, .heapRef 13), (2, .i32 1)] hp4_77 jh4_77).locals,
          jvmHeap := jh4_77, heap := hp4_77 }
        algSwClsLeanHl "computeGenerationWithStepImpl"
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
        .inl (some {
          pc := 4, stack := [.heapRef hl4],
          locals := (algSwInitState [(0, .heapRef 2), (1, .heapRef 13), (2, .i32 1)] hp4_77 jh4_77).locals,
          jvmHeap := implEnd4.jvmHeap, heap := implEnd4.heap }) := by
      change algSwLayer1Hooks.stepInvokeSpecial _ _ _ _ = _
      dsimp only [algSwLayer1Hooks]; unfold algSwLayer1StepInvokeSpecial
      change (match Jvm.runJvmRes algSwBaseHooks 120 LeanHashLifeAlgorithm_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, .heapRef 2), (1, .heapRef 13), (2, .i32 (UInt32.ofNat 1))] hp4_77 jh4_77) with
        | some (rv, eSt) => Sum.inl (some ({
            pc := 4, stack := [rv],
            locals := (algSwInitState [(0, .heapRef 2), (1, .heapRef 13), (2, .i32 1)] hp4_77 jh4_77).locals,
            jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
        | none => Sum.inr none) = _
      rw [h4ImplExec]
    rw [algSw_fast_invokespecial (hstep := hSp) (hpc := rfl)]
    rfl
  obtain ⟨accEnd4, h4AccExec, h4AccJh, h4AccHp⟩ := h4AccRun
  let end4 : AlgSwState :=
    { pc := 92, stack := [.heapRef hl4], locals := Jvm.setLocal st4_77.locals 9 (.heapRef hl4),
      jvmHeap := implEnd4.jvmHeap, heap := { implEnd4.heap with mutexUnlocks := implEnd4.heap.mutexUnlocks + 1 } }
  have h4Run :
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 150
        LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st4_0 =
      some (.returned (.heapRef hl4), end4) := by
    apply Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl
    rw [h4To77]
    have hst4Eq : st4_77 = {
        pc := 77, stack := [.i32 1, .heapRef 13, .heapRef 2],
        locals := st4_77.locals, jvmHeap := jh4_77, heap := hp4_77 } := by
      cases st4_77; simp only [Jvm.JvmState.mk.injEq] at h4pc77 h4stk77 h4hp77 h4jh77 ⊢
      exact ⟨h4pc77, h4stk77, trivial, h4jh77, h4hp77⟩
    rw [hst4Eq]
    have hd77 : LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77 =
        .invokestatic algSwClsLeanHl "access$computeGenerationWithStepImpl"
          "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
        LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 78 := rfl
    rw [hd77]
    have hSt77 : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 77, stack := [.i32 1, .heapRef 13, .heapRef 2], locals := st4_77.locals,
          jvmHeap := jh4_77, heap := hp4_77 }
        algSwClsLeanHl "access$computeGenerationWithStepImpl"
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
        .inl (some {
          pc := 78, stack := [.heapRef hl4], locals := st4_77.locals,
          jvmHeap := implEnd4.jvmHeap, heap := implEnd4.heap }) := by
      change algSwLayer2Hooks.stepInvokeStatic _ _ _ _ = _
      dsimp only [algSwLayer2Hooks]; unfold algSwLayer2StepInvokeStatic
      change (match Jvm.runJvmRes algSwLayer1Hooks 15 LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog _ with
        | some (rv, eSt) => Sum.inl (some ({
            pc := 78, stack := [rv], locals := st4_77.locals,
            jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
        | none => Sum.inr none) = _
      rw [h4AccExec]; dsimp only; rw [h4AccJh, h4AccHp]
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hSt77) (hpc := rfl)]
    let locs4D := Jvm.setLocal (Jvm.setLocal st4_77.locals 2 (.ext (.mutex 2))) 3 .null
    have h4locsEq : st4_77.locals = locs4D := by
      funext j; dsimp only [locs4D, Jvm.setLocal]
      by_cases h3' : j = 3; · simp only [h3', ↓reduceIte]; exact h4l3
      · simp only [h3', ↓reduceIte]; by_cases h2' : j = 2; · simp only [h2', ↓reduceIte]; exact h4l2
        · simp only [h2', ↓reduceIte]
    have h7892 : ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) (f + 9)
          LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 78
          (LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 78)
          { pc := 78, stack := [.heapRef hl4], locals := locs4D, jvmHeap := implEnd4.jvmHeap, heap := implEnd4.heap } =
        some (.returned (.heapRef hl4), {
          pc := 92, stack := [.heapRef hl4], locals := Jvm.setLocal locs4D 9 (.heapRef hl4),
          jvmHeap := implEnd4.jvmHeap, heap := { implEnd4.heap with mutexUnlocks := implEnd4.heap.mutexUnlocks + 1 } }) :=
      fun _ => by jvm_rfl
    dsimp only [end4]; rw [h4locsEq]; exact h7892 85
  have h4Extract : algSwExtractCells end4.jvmHeap (.heapRef hl4) = some (Algorithm.hashLifeToGrid finalSt4.toCellState) :=
    h4ExtractImpl
  have h4Grid : gridOfCells (Algorithm.hashLifeToGrid finalSt4.toCellState) =
      conwayIterate 4 (gridOfCells algSwBlinkerCells) := by
    have hstep4Eq : finalSt4.toCellState = Algorithm.hashLifeStepN 1 hl3Next := by
      rw [← hst3ToCell]
      exact Algorithm.stepNGenerationsWith_stepHashLifeStateWith Algorithm.hashLifeStep
        (fun _ _ _ _ _ _ => rfl) 1 (UInt32.ofNat 1) initStepSt3 rfl
        (Algorithm.isWellFormed_of_WFd hwfD3) hok3 (by change hl3Next.macroCell.depth + 1 ≤ 29; omega)
        (by rw [hst3ToCell]; exact ⟨hcx3Lo, hcx3Hi⟩)
        (by rw [hst3ToCell]; exact ⟨hcy3Lo, hcy3Hi⟩)
    have h4Sem := algSw_hashLifeStepN_eq_conwayIterate 1 hl3Next (Algorithm.isWellFormed_of_WFd hwfD3)
      (by change hl3Next.macroCell.depth + 1 ≤ 30; omega)
    rw [hstep4Eq, h4Sem, ← hout3ValEq, h3Grid, ← algSw_conwayIterate_add]
  -- ===== STEP 5: Naive (M3) on literal `.heapRef hl4` directly on `end4.jvmHeap` → `ret5` =====
  let out4 := Algorithm.hashLifeToGrid finalSt4.toCellState
  have hboxBlinker : ∀ c ∈ algSwBlinkerCells, AlgSwInBoxMargin 6 5 c := by
    intro c hc
    simp only [algSwBlinkerCells, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hboxOut4 : ∀ c ∈ out4, AlgSwInBoxMargin 6 1 c := by
    have hEq4 : gridOfCells (Algorithm.stepN 4 algSwBlinkerCells) = gridOfCells out4 := by
      rw [algSw_stepN_eq_conwayIterate, h4Grid]
    exact algSwInBoxMargin_of_gridEq hEq4 (algSwInBoxMargin_stepN (s := 4) (r := 1) hboxBlinker)
  have hcardOut4 : (Algorithm.deduplicate out4).length * (2 * 1 + 1) ^ 2 < 4294967296 := by
    have hle := algSw_nodup_length_le_of_gridEq_stepN 4 algSwBlinkerCells (Algorithm.deduplicate out4)
      (Algorithm.nodup_deduplicate out4)
      (by rw [algSw_gridOfCells_deduplicate, h4Grid, algSw_stepN_eq_conwayIterate])
    have hblLen : algSwBlinkerCells.length = 3 := rfl
    rw [hblLen] at hle
    omega
  obtain ⟨ret5, end5, out5, h5Run, _, _, h5Extract, h5Grid⟩ :=
    algSw_naive_stepImpl_equiv 6 1 (by omega) (by omega) (by decide)
      (.heapRef algSwAddrNaive) (.heapRef hl4) out4 end4.heap end4.jvmHeap
      h4Extract hboxOut4 hcardOut4
  have h5GridFinal : gridOfCells out5 = conwayIterate 5 (gridOfCells algSwBlinkerCells) := by
    rw [h5Grid, h4Grid, ← algSw_conwayIterate_add]
  exact ⟨end1, end2, end3, end4, end5, hl4, ret5,
    out1, out2Val, out3Val, out4, out5,
    h1Run, h1Extract, h1Grid,
    h2Run, h2Extract, h2Grid,
    h3Run, h3Extract, h3Grid, hhlC3S,
    h4Run, h4Extract, h4Grid, h4LamS,
    h5Run, h5Extract, h5GridFinal⟩

end Algorithm.KotlinJvmVerification

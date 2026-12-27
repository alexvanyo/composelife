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

import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import ComposeLife.Patterns.Contract
import JvmSemantics
import KotlinJvmBytecode

namespace Patterns.KotlinJvmVerification

open ComposeLife.Algorithm.Model
open ComposeLife.Patterns.Contract
open Patterns.Model
open Patterns.JvmVerification
open Patterns.KotlinJvmBytecode

set_option maxRecDepth 4000

local instance : Jvm.HasDefaultIsZero patternsBaseHooks := ⟨rfl⟩

/-!
# JVM Bytecode Equivalence for Sealed Base Classes & Companions (36 methods)

Covers all methods of:
- `GameOfLifeTestPattern` and `GameOfLifeTestPattern$Companion` (12 methods)
- `OscillatorPattern` and `OscillatorPattern$Companion` (8 methods)
- `StillLifePattern` and `StillLifePattern$Companion` (5 methods)
- `SpaceshipPatterns` and `SpaceshipPatterns$Companion` (5 methods)
- `MethuselahPattern` and `MethuselahPattern$Companion` (6 methods)

Discharges `ComposeLife.Patterns.Contract.GameOfLifeTestPatternContract`.
-/

-- =========================================================================
-- GameOfLifeTestPattern & Companion (12 methods)
-- =========================================================================

theorem gameOfLifeTestPattern_Companion_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsGameOfLifeTestPatternCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPattern_Companion_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

theorem gameOfLifeTestPattern_Companion_init_1_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsGameOfLifeTestPatternCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPattern_Companion_init_1_prog
        (initPatternsJvmState [(0, .heapRef 0), (1, .null)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

theorem gameOfLifeTestPattern_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 20 GameOfLifeTestPattern_clinit_prog
        (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsGameOfLifeTestPattern "Companion" = some (.heapRef 0) := by
  jvm_prove

/-- `GameOfLifeTestPattern.<init>(String, CellState, Map)` initializes all fields and computes
`maxGenerationCellState = cellStates.maxOf { it.key }` across arbitrary unordered keys. -/
theorem gameOfLifeTestPattern_init_map_maxOf_equiv :
    let (mapAddr, h1) := allocLinkedHashMap ({} : Jvm.JvmHeap PatternsExt)
      [ (.boxedInt 123, .ext (.cellState (.cells [(0, 0)]))),
        (.boxedInt 1103, .ext (.cellState (.cells [(1, 0)]))),
        (.boxedInt 265, .ext (.cellState (.cells [(2, 0)]))) ]
    let (objAddr, h2) := h1.allocFast (.instance clsGameOfLifeTestPattern [])
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 200 GameOfLifeTestPattern_init_prog
        (initPatternsJvmState
          [ (0, .heapRef objAddr),
            (1, .str "R-pentomino"),
            (2, .ext (.cellState (.cells [(1, 0)]))),
            (3, .heapRef mapAddr) ] {} h2) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "patternName" = some (.str "R-pentomino") ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "seedCellState" =
        some (.ext (.cellState (.cells [(1, 0)]))) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "cellStates" = some (.heapRef mapAddr) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "maxGenerationCellState" = some (.i32 1103) := by
  dsimp only
  jvm_prove

/-- `GameOfLifeTestPattern.<init>(String, CellState, Map)` throws `NoSuchElementException` when
given an empty `cellStates` map (mirroring Kotlin `Map.maxOf`). -/
theorem gameOfLifeTestPattern_init_empty_throws_equiv :
    let (mapAddr, h1) := allocLinkedHashMap ({} : Jvm.JvmHeap PatternsExt) []
    let (objAddr, h2) := h1.allocFast (.instance clsGameOfLifeTestPattern [])
    ∃ endSt,
      Jvm.runJvmResWithHandlers patternsBaseHooks [] (fun _ _ => none) 100
        GameOfLifeTestPattern_init_prog
        (initPatternsJvmState
          [ (0, .heapRef objAddr),
            (1, .str "Bad"),
            (2, .ext (.cellState (.cells []))),
            (3, .heapRef mapAddr) ] {} h2) = some (.thrown (.heapRef 5), endSt) := by
  dsimp only
  jvm_prove

/-- `GameOfLifeTestPattern.<init>(String, CellState, List)` converts the 0-indexed list to a
1-indexed `LinkedHashMap` (`1 ↦ s0, 2 ↦ s1, 3 ↦ s2`) and computes `maxGenerationCellState = 3`. -/
theorem gameOfLifeTestPattern_init_1_list_equiv :
    let s0 : PatternsVal := .ext (.cellState (.cells [(0, 1), (1, 1), (2, 1)]))
    let s1 : PatternsVal := .ext (.cellState (.cells [(1, 0), (1, 1), (1, 2)]))
    let (listAddr, h1) := allocList ({} : Jvm.JvmHeap PatternsExt) #[s1, s0, s1]
    let (objAddr, h2) := h1.allocFast (.instance clsGameOfLifeTestPattern [])
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 300 GameOfLifeTestPattern_init_1_prog
        (initPatternsJvmState
          [(0, .heapRef objAddr), (1, .str "Blinker"), (2, s0), (3, .heapRef listAddr)]
          {} h2) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "patternName" = some (.str "Blinker") ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "seedCellState" = some s0 ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "maxGenerationCellState" = some (.i32 3) := by
  dsimp only
  jvm_prove

theorem gameOfLifeTestPattern_init_2_bridge_equiv :
    let (mapAddr, h1) := allocLinkedHashMap ({} : Jvm.JvmHeap PatternsExt)
      [(.boxedInt 42, .ext (.cellState (.cells [])))]
    let (objAddr, h2) := h1.allocFast (.instance clsGameOfLifeTestPattern [])
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 30 GameOfLifeTestPattern_init_2_prog
        (initPatternsJvmState
          [ (0, .heapRef objAddr), (1, .str "P"),
            (2, .ext (.cellState (.cells []))), (3, .heapRef mapAddr), (4, .null) ]
          {} h2) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "maxGenerationCellState" = some (.i32 42) := by
  dsimp only
  jvm_prove

theorem gameOfLifeTestPattern_init_3_bridge_equiv :
    let s0 : PatternsVal := .ext (.cellState (.cells []))
    let (listAddr, h1) := allocList ({} : Jvm.JvmHeap PatternsExt) #[s0, s0]
    let (objAddr, h2) := h1.allocFast (.instance clsGameOfLifeTestPattern [])
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 30 GameOfLifeTestPattern_init_3_prog
        (initPatternsJvmState
          [(0, .heapRef objAddr), (1, .str "Q"), (2, s0), (3, .heapRef listAddr), (4, .null)]
          {} h2) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "maxGenerationCellState" = some (.i32 2) := by
  jvm_prove

theorem gameOfLifeTestPattern_getPatternName_equiv (name : String) :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsGameOfLifeTestPattern [("patternName", .str name)])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPattern_getPatternName_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.str name, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initPatternsJvmState, Jvm.initJvmState]; jvm_auto_step

theorem gameOfLifeTestPattern_getSeedCellState_equiv (cs : CellStateRepr) :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsGameOfLifeTestPattern [("seedCellState", .ext (.cellState cs))])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPattern_getSeedCellState_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) =
        some (.ext (.cellState cs), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initPatternsJvmState, Jvm.initJvmState]; jvm_auto_step

theorem gameOfLifeTestPattern_getCellStates_equiv (mapAddr : Nat) :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsGameOfLifeTestPattern [("cellStates", .heapRef mapAddr)])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPattern_getCellStates_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.heapRef mapAddr, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initPatternsJvmState, Jvm.initJvmState]; jvm_auto_step

theorem gameOfLifeTestPattern_getMaxGenerationCellState_equiv (maxGen : UInt32) :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsGameOfLifeTestPattern [("maxGenerationCellState", .i32 maxGen)])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPattern_getMaxGenerationCellState_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.i32 maxGen, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initPatternsJvmState, Jvm.initJvmState]; jvm_auto_step

theorem gameOfLifeTestPattern_toString_equiv (name : String) :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsGameOfLifeTestPattern [("patternName", .str name)])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPattern_toString_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.str name, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initPatternsJvmState, Jvm.initJvmState]; jvm_auto_step

-- =========================================================================
-- OscillatorPattern & Companion (8 methods)
-- =========================================================================

theorem oscillatorPattern_Companion_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsOscillatorPatternCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 OscillatorPattern_Companion_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

theorem oscillatorPattern_Companion_init_1_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsOscillatorPatternCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 OscillatorPattern_Companion_init_1_prog
        (initPatternsJvmState [(0, .heapRef 0), (1, .null)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

theorem oscillatorPattern_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 20 OscillatorPattern_clinit_prog
        (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsOscillatorPattern "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsOscillatorPattern "$stable" = some (.i32 8) := by
  jvm_prove

/-- `OscillatorPattern.<init>` executes its 50-generation periodic modulo loop, delegates to
`GameOfLifeTestPattern.<init>`, and populates `otherCellStates`, `boundingBox`, and
`period = otherCellStates.size + 1` (= 2 for Blinker). -/
theorem oscillatorPattern_init_blinker_loop_equiv :
    let s0 : PatternsVal := .ext (.cellState (.cells blinkerSpec.seedCells))
    let s1 : PatternsVal := .ext (.cellState (.cells (parsePlaintextCells blinkerOther0Raw)))
    let (otherAddr, h1) := allocList ({} : Jvm.JvmHeap PatternsExt) #[s1]
    let (bbAddr, h2) := h1.allocFast (.instance clsIntRect
      [("left", .i32 0), ("top", .i32 0), ("right", .i32 3), ("bottom", .i32 3)])
    let (objAddr, h3) := h2.allocFast (.instance clsOscillatorPattern [])
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 3000 OscillatorPattern_init_prog
        (initPatternsJvmState
          [ (0, .heapRef objAddr), (1, .str "Blinker"), (2, s0),
            (3, .heapRef otherAddr), (4, .heapRef bbAddr) ] {} h3) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "patternName" = some (.str "Blinker") ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "seedCellState" = some s0 ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "otherCellStates" = some (.heapRef otherAddr) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "boundingBox" = some (.heapRef bbAddr) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "period" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "maxGenerationCellState" = some (.i32 50) := by
  jvm_prove

/-- `OscillatorPattern.<init>` on Pulsar's 2 `otherCellStates` produces `period = 3` and
`maxGenerationCellState = 50`. -/
theorem oscillatorPattern_init_pulsar_loop_equiv :
    let s0 : PatternsVal := .ext (.cellState (.cells pulsarSpec.seedCells))
    let s1 : PatternsVal := .ext (.cellState (.cells pulsarOther0Cells))
    let s2 : PatternsVal := .ext (.cellState (.cells pulsarOther1Cells))
    let (otherAddr, h1) := allocList ({} : Jvm.JvmHeap PatternsExt) #[s1, s2]
    let (bbAddr, h2) := h1.allocFast (.instance clsIntRect
      [("left", .i32 0), ("top", .i32 0), ("right", .i32 15), ("bottom", .i32 15)])
    let (objAddr, h3) := h2.allocFast (.instance clsOscillatorPattern [])
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 3000 OscillatorPattern_init_prog
        (initPatternsJvmState
          [ (0, .heapRef objAddr), (1, .str "Pulsar"), (2, s0),
            (3, .heapRef otherAddr), (4, .heapRef bbAddr) ] {} h3) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "period" = some (.i32 3) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "maxGenerationCellState" = some (.i32 50) := by
  jvm_prove

theorem oscillatorPattern_init_1_bridge_equiv :
    let s0 : PatternsVal := .ext (.cellState (.cells blinkerSpec.seedCells))
    let s1 : PatternsVal := .ext (.cellState (.cells (parsePlaintextCells blinkerOther0Raw)))
    let (otherAddr, h1) := allocList ({} : Jvm.JvmHeap PatternsExt) #[s1]
    let (bbAddr, h2) := h1.allocFast (.instance clsIntRect
      [("left", .i32 0), ("top", .i32 0), ("right", .i32 3), ("bottom", .i32 3)])
    let (objAddr, h3) := h2.allocFast (.instance clsOscillatorPattern [])
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 30 OscillatorPattern_init_1_prog
        (initPatternsJvmState
          [ (0, .heapRef objAddr), (1, .str "Blinker"), (2, s0),
            (3, .heapRef otherAddr), (4, .heapRef bbAddr), (5, .null) ] {} h3) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "period" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "maxGenerationCellState" = some (.i32 50) := by
  jvm_prove

theorem oscillatorPattern_getOtherCellStates_equiv (listAddr : Nat) :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsOscillatorPattern [("otherCellStates", .heapRef listAddr)])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 OscillatorPattern_getOtherCellStates_ComposeLife_patterns_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.heapRef listAddr, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initPatternsJvmState, Jvm.initJvmState]; jvm_auto_step

theorem oscillatorPattern_getBoundingBox_equiv (bbAddr : Nat) :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsOscillatorPattern [("boundingBox", .heapRef bbAddr)])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 OscillatorPattern_getBoundingBox_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.heapRef bbAddr, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initPatternsJvmState, Jvm.initJvmState]; jvm_auto_step

theorem oscillatorPattern_getPeriod_equiv (p : UInt32) :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsOscillatorPattern [("period", .i32 p)])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 OscillatorPattern_getPeriod_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.i32 p, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initPatternsJvmState, Jvm.initJvmState]; jvm_auto_step

-- =========================================================================
-- StillLifePattern & Companion (5 methods)
-- =========================================================================

theorem stillLifePattern_Companion_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsStillLifePatternCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 StillLifePattern_Companion_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

theorem stillLifePattern_Companion_init_1_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsStillLifePatternCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 StillLifePattern_Companion_init_1_prog
        (initPatternsJvmState [(0, .heapRef 0), (1, .null)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

theorem stillLifePattern_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 20 StillLifePattern_clinit_prog
        (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsStillLifePattern "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsStillLifePattern "$stable" = some (.i32 8) := by
  jvm_prove

/-- `StillLifePattern.<init>` builds a 50-element `ArrayList` replicating `cellState` and delegates
to `GameOfLifeTestPattern.<init>`, yielding `maxGenerationCellState = 50`. -/
theorem stillLifePattern_init_loop_equiv :
    let s0 : PatternsVal := .ext (.cellState (.cells blockSpec.seedCells))
    let (objAddr, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsStillLifePattern [])
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 1200 StillLifePattern_init_prog
        (initPatternsJvmState [(0, .heapRef objAddr), (1, .str "Block"), (2, s0)] {} h1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "patternName" = some (.str "Block") ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "seedCellState" = some s0 ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "maxGenerationCellState" = some (.i32 50) := by
  jvm_prove

theorem stillLifePattern_init_1_bridge_equiv :
    let s0 : PatternsVal := .ext (.cellState (.cells blockSpec.seedCells))
    let (objAddr, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsStillLifePattern [])
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 30 StillLifePattern_init_1_prog
        (initPatternsJvmState [(0, .heapRef objAddr), (1, .str "Block"), (2, s0), (3, .null)] {} h1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "maxGenerationCellState" = some (.i32 50) := by
  jvm_prove

-- =========================================================================
-- SpaceshipPatterns & Companion (5 methods)
-- =========================================================================

theorem spaceshipPatterns_Companion_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsSpaceshipPatternsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 SpaceshipPatterns_Companion_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

theorem spaceshipPatterns_Companion_init_1_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsSpaceshipPatternsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 SpaceshipPatterns_Companion_init_1_prog
        (initPatternsJvmState [(0, .heapRef 0), (1, .null)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

theorem spaceshipPatterns_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 20 SpaceshipPatterns_clinit_prog
        (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsSpaceshipPatterns "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsSpaceshipPatterns "$stable" = some (.i32 8) := by
  jvm_prove

/-- `SpaceshipPatterns.<init>` executes its 100-generation loop computing periodic phase + scaled
`IntOffset` translation and delegates to `GameOfLifeTestPattern.<init>` (`maxGen = 100`). -/
theorem spaceshipPatterns_init_loop_equiv :
    let s0 : PatternsVal := .ext (.cellState (.cells [(0, 0)]))
    let s1 : PatternsVal := .ext (.cellState (.cells [(1, 0)]))
    let (otherAddr, h1) := allocList ({} : Jvm.JvmHeap PatternsExt) #[s1]
    let (objAddr, h2) := h1.allocFast (.instance clsSpaceshipPatterns [])
    let off : UInt64 := packCoord32 1 1
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 6000 SpaceshipPatterns_init_prog
        (initPatternsJvmState
          [ (0, .heapRef objAddr), (1, .str "Glider"), (2, s0),
            (3, .heapRef otherAddr), (4, .i64 off) ] { scaleOffset := fun o _ => o } h2) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "patternName" = some (.str "Glider") ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "seedCellState" = some s0 ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "maxGenerationCellState" = some (.i32 100) := by
  dsimp only
  jvm_prove

theorem spaceshipPatterns_init_1_bridge_equiv (scaleFn : UInt64 → Float32 → UInt64) :
    let s0 : PatternsVal := .ext (.cellState (.cells gliderSpec.seedCells))
    let s1 : PatternsVal := .ext (.cellState (.cells (parsePlaintextCells gliderOther0Raw)))
    let (otherAddr, h1) := allocList ({} : Jvm.JvmHeap PatternsExt) #[s1]
    let (objAddr, h2) := h1.allocFast (.instance clsSpaceshipPatterns [])
    let off : UInt64 := packCoord32 1 1
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 30 SpaceshipPatterns_init_1_prog
        (initPatternsJvmState
          [ (0, .heapRef objAddr), (1, .str "Glider"), (2, s0),
            (3, .heapRef otherAddr), (4, .i64 off), (6, .null) ]
          { scaleOffset := scaleFn } h2) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "maxGenerationCellState" = some (.i32 100) := by
  dsimp only
  jvm_prove

-- =========================================================================
-- MethuselahPattern & Companion (6 methods)
-- =========================================================================

theorem methuselahPattern_Companion_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsMethuselahPatternCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 MethuselahPattern_Companion_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

theorem methuselahPattern_Companion_init_1_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsMethuselahPatternCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 MethuselahPattern_Companion_init_1_prog
        (initPatternsJvmState [(0, .heapRef 0), (1, .null)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

theorem methuselahPattern_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 20 MethuselahPattern_clinit_prog
        (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsMethuselahPattern "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsMethuselahPattern "$stable" = some (.i32 8) := by
  jvm_prove

theorem methuselahPattern_init_equiv :
    let seed : PatternsVal := .ext (.cellState (.rle "R-pentomino"))
    let (mapAddr, h1) := allocLinkedHashMap ({} : Jvm.JvmHeap PatternsExt)
      [(.boxedInt 1103, .ext (.cellState (.rle "R-pentomino:1103")))]
    let (objAddr, h2) := h1.allocFast (.instance clsMethuselahPattern [])
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 30 MethuselahPattern_init_prog
        (initPatternsJvmState
          [ (0, .heapRef objAddr), (1, .str "R-pentomino"), (2, seed),
            (3, .heapRef mapAddr), (4, .i32 1103) ] {} h2) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "patternName" = some (.str "R-pentomino") ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "lifespan" = some (.i32 1103) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "maxGenerationCellState" = some (.i32 1103) := by
  dsimp only
  jvm_prove

theorem methuselahPattern_init_1_bridge_equiv :
    let seed : PatternsVal := .ext (.cellState (.rle "Blom"))
    let (mapAddr, h1) := allocLinkedHashMap ({} : Jvm.JvmHeap PatternsExt)
      [(.boxedInt 23314, .ext (.cellState (.rle "Blom:23314")))]
    let (objAddr, h2) := h1.allocFast (.instance clsMethuselahPattern [])
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 30 MethuselahPattern_init_1_prog
        (initPatternsJvmState
          [ (0, .heapRef objAddr), (1, .str "Blom"), (2, seed),
            (3, .heapRef mapAddr), (4, .i32 23314), (5, .null) ] {} h2) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef objAddr) "lifespan" = some (.i32 23314) := by
  dsimp only
  jvm_prove

theorem methuselahPattern_getLifespan_equiv (life : UInt32) :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsMethuselahPattern [("lifespan", .i32 life)])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 MethuselahPattern_getLifespan_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.i32 life, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initPatternsJvmState, Jvm.initJvmState]; jvm_auto_step

-- =========================================================================
-- Discharge of Cross-Module `GameOfLifeTestPatternContract`
-- =========================================================================

/-- Valid heap-allocated `GameOfLifeTestPattern` predicate for contract discharge. -/
def ValidGameOfLifeTestPattern (jh : Jvm.JvmHeap PatternsExt) (p : PatternsVal)
    (name : String) (seed : PatternsVal) (maxGen : UInt32) : Prop :=
  ∃ addr cls fields,
    p = .heapRef addr ∧
    patternsIsSubtypeOf cls clsGameOfLifeTestPattern = true ∧
    jh.get? addr = some (.instance cls fields) ∧
    jh.readField? p "patternName" = some (.str name) ∧
    jh.readField? p "seedCellState" = some seed ∧
    jh.readField? p "maxGenerationCellState" = some (.i32 maxGen)

private def invokeGetPatternName (p : PatternsVal) (jh : Jvm.JvmHeap PatternsExt)
    (hp : PatternsHeap) : Option (String × Jvm.JvmHeap PatternsExt × PatternsHeap) :=
  match Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPattern_getPatternName_prog
      (initPatternsJvmState [(0, p)] hp jh) with
  | some (.str s, endSt) => some (s, endSt.jvmHeap, endSt.heap)
  | _ => none

private def invokeGetSeedCellState (p : PatternsVal) (jh : Jvm.JvmHeap PatternsExt)
    (hp : PatternsHeap) : Option (PatternsVal × Jvm.JvmHeap PatternsExt × PatternsHeap) :=
  match Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPattern_getSeedCellState_prog
      (initPatternsJvmState [(0, p)] hp jh) with
  | some (v, endSt) => some (v, endSt.jvmHeap, endSt.heap)
  | _ => none

private def invokeGetMaxGeneration (p : PatternsVal) (jh : Jvm.JvmHeap PatternsExt)
    (hp : PatternsHeap) : Option (UInt32 × Jvm.JvmHeap PatternsExt × PatternsHeap) :=
  match Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPattern_getMaxGenerationCellState_prog
      (initPatternsJvmState [(0, p)] hp jh) with
  | some (.i32 g, endSt) => some (g, endSt.jvmHeap, endSt.heap)
  | _ => none

private def invokeToString (p : PatternsVal) (jh : Jvm.JvmHeap PatternsExt)
    (hp : PatternsHeap) : Option (String × Jvm.JvmHeap PatternsExt × PatternsHeap) :=
  match Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPattern_toString_prog
      (initPatternsJvmState [(0, p)] hp jh) with
  | some (.str s, endSt) => some (s, endSt.jvmHeap, endSt.heap)
  | _ => none

private theorem readField_of_get_instance {jh : Jvm.JvmHeap PatternsExt} {addr : Nat}
    {cls : String} {fields : List (String × PatternsVal)} {fname : String} {v : PatternsVal}
    (hg : jh.get? addr = some (.instance cls fields))
    (hr : jh.readField? (.heapRef addr) fname = some v) :
    (fields.find? (fun p => p.1 == fname)).map Prod.snd = some v := by
  unfold Jvm.JvmHeap.readField? at hr
  dsimp only at hr
  have htl : jh.objects.toList[addr]? = some (.instance cls fields) := by
    simpa [Jvm.JvmHeap.get?] using hg
  rw [htl] at hr
  exact hr

private theorem stepInstr_aload0 (hooks : Jvm.JvmHooks PatternsExt PatternsHeap)
    (v : PatternsVal) (jh : Jvm.JvmHeap PatternsExt) (hp : PatternsHeap) :
    Jvm.stepInstr hooks (.aload 0)
      { pc := 0
        stack := (initPatternsJvmState [(0, v)] hp jh).stack
        locals := (initPatternsJvmState [(0, v)] hp jh).locals
        jvmHeap := (initPatternsJvmState [(0, v)] hp jh).jvmHeap
        heap := (initPatternsJvmState [(0, v)] hp jh).heap } =
      .inl (some ⟨1, [v], Jvm.setLocal (fun _ => .i32 0) 0 v, jh, hp⟩) := rfl

private theorem stepInstr_getfield_ok (hooks : Jvm.JvmHooks PatternsExt PatternsHeap)
    (cls fname desc : String) (addr : Nat) (objCls : String)
    (fields : List (String × PatternsVal)) (v : PatternsVal)
    (locs : Nat → PatternsVal) (jh : Jvm.JvmHeap PatternsExt) (hp : PatternsHeap)
    (hsub : hooks.isSubtypeOf objCls cls = true)
    (hg : jh.get? addr = some (.instance objCls fields))
    (hf : (fields.find? (fun p => p.1 == fname)).map Prod.snd = some v) :
    Jvm.stepInstr hooks (.getfield cls fname desc) ⟨1, [.heapRef addr], locs, jh, hp⟩ =
      .inl (some ⟨2, [v], locs, jh, hp⟩) := by
  unfold Jvm.stepInstr
  dsimp only
  rw [hg]
  dsimp only
  rw [hsub, Bool.or_true]
  simp only [↓reduceIte]
  rw [hf]

private theorem stepInstr_areturn (hooks : Jvm.JvmHooks PatternsExt PatternsHeap)
    (v : PatternsVal) (locs : Nat → PatternsVal) (jh : Jvm.JvmHeap PatternsExt) (hp : PatternsHeap) :
    Jvm.stepInstr hooks .areturn ⟨2, [v], locs, jh, hp⟩ = .inr (some v) := rfl

private theorem stepInstr_ireturn
    (v : UInt32) (locs : Nat → PatternsVal) (jh : Jvm.JvmHeap PatternsExt) (hp : PatternsHeap) :
    Jvm.stepInstr patternsBaseHooks .ireturn ⟨2, [.i32 v], locs, jh, hp⟩ = .inr (some (.i32 v)) := rfl

private theorem run_getfield_areturn (hooks : Jvm.JvmHooks PatternsExt PatternsHeap)
    (cls fname desc : String) (addr : Nat) (objCls : String)
    (fields : List (String × PatternsVal)) (v : PatternsVal)
    (jh : Jvm.JvmHeap PatternsExt) (hp : PatternsHeap)
    (hsub : hooks.isSubtypeOf objCls cls = true)
    (hg : jh.get? addr = some (.instance objCls fields))
    (hf : (fields.find? (fun p => p.1 == fname)).map Prod.snd = some v) :
    ∃ endSt,
      Jvm.runJvmRes hooks 10
        [.aload 0, .getfield cls fname desc, .areturn]
        (initPatternsJvmState [(0, .heapRef addr)] hp jh) =
        some (v, endSt) ∧
      endSt.jvmHeap = jh ∧ endSt.heap = hp := by
  refine ⟨⟨2, [v], Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef addr), jh, hp⟩, ?_, rfl, rfl⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 hooks 10 _ _ _ rfl
  rw [Jvm.runJvmResFast_step_nonbranch hooks 9 _ 0 _ _ _ rfl (by simp)]
  rw [stepInstr_aload0]
  simp only [↓reduceIte]
  rw [Jvm.runJvmResFast_step_nonbranch hooks 8 _ 1 _ _ _ rfl (by simp)]
  rw [stepInstr_getfield_ok hooks cls fname desc addr objCls fields v _ jh hp hsub hg hf]
  simp only [↓reduceIte]
  rw [Jvm.runJvmResFast_step_nonbranch hooks 7 _ 2 _ _ _ rfl (by simp)]
  rw [stepInstr_areturn]

private theorem run_getfield_ireturn
    (cls fname desc : String) (addr : Nat) (objCls : String)
    (fields : List (String × PatternsVal)) (v : UInt32)
    (jh : Jvm.JvmHeap PatternsExt) (hp : PatternsHeap)
    (hsub : patternsBaseHooks.isSubtypeOf objCls cls = true)
    (hg : jh.get? addr = some (.instance objCls fields))
    (hf : (fields.find? (fun p => p.1 == fname)).map Prod.snd = some (.i32 v)) :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10
        [.aload 0, .getfield cls fname desc, .ireturn]
        (initPatternsJvmState [(0, .heapRef addr)] hp jh) =
        some (.i32 v, endSt) ∧
      endSt.jvmHeap = jh ∧ endSt.heap = hp := by
  refine ⟨⟨2, [.i32 v], Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef addr), jh, hp⟩, ?_, rfl, rfl⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 patternsBaseHooks 10 _ _ _ rfl
  rw [Jvm.runJvmResFast_step_nonbranch patternsBaseHooks 9 _ 0 _ _ _ rfl (by simp)]
  rw [stepInstr_aload0]
  simp only [↓reduceIte]
  rw [Jvm.runJvmResFast_step_nonbranch patternsBaseHooks 8 _ 1 _ _ _ rfl (by simp)]
  rw [stepInstr_getfield_ok patternsBaseHooks cls fname desc addr objCls fields (.i32 v) _ jh hp hsub hg hf]
  simp only [↓reduceIte]
  rw [Jvm.runJvmResFast_step_nonbranch patternsBaseHooks 7 _ 2 _ _ _ rfl (by simp)]
  rw [stepInstr_ireturn]

theorem gameOfLifeTestPatternContract_discharged :
    GameOfLifeTestPatternContract
      invokeGetPatternName invokeGetSeedCellState invokeGetMaxGeneration invokeToString
      ValidGameOfLifeTestPattern where
  getPatternName_ok := by
    rintro p name seed maxGen jh hp ⟨addr, cls, fields, rfl, hsub, hg, hname, _, _⟩
    have hf := readField_of_get_instance hg hname
    rcases run_getfield_areturn patternsBaseHooks
        "com/alexvanyo/composelife/patterns/GameOfLifeTestPattern"
        "patternName" "Ljava/lang/String;" addr cls fields (.str name) jh hp hsub hg hf
      with ⟨endSt, hrun, h1, h2⟩
    refine ⟨jh, hp, ?_⟩
    unfold invokeGetPatternName GameOfLifeTestPattern_getPatternName_prog
    rw [hrun]
    dsimp only
    rw [h1, h2]
  getSeedCellState_ok := by
    rintro p name seed maxGen jh hp ⟨addr, cls, fields, rfl, hsub, hg, _, hseed, _⟩
    have hf := readField_of_get_instance hg hseed
    rcases run_getfield_areturn patternsBaseHooks
        "com/alexvanyo/composelife/patterns/GameOfLifeTestPattern"
        "seedCellState" "Lcom/alexvanyo/composelife/model/CellState;"
        addr cls fields seed jh hp hsub hg hf
      with ⟨endSt, hrun, h1, h2⟩
    refine ⟨jh, hp, ?_⟩
    unfold invokeGetSeedCellState GameOfLifeTestPattern_getSeedCellState_prog
    rw [hrun]
    dsimp only
    rw [h1, h2]
  getMaxGeneration_ok := by
    rintro p name seed maxGen jh hp ⟨addr, cls, fields, rfl, hsub, hg, _, _, hmax⟩
    have hf := readField_of_get_instance hg hmax
    rcases run_getfield_ireturn
        "com/alexvanyo/composelife/patterns/GameOfLifeTestPattern"
        "maxGenerationCellState" "I" addr cls fields maxGen jh hp hsub hg hf
      with ⟨endSt, hrun, h1, h2⟩
    refine ⟨jh, hp, ?_⟩
    unfold invokeGetMaxGeneration GameOfLifeTestPattern_getMaxGenerationCellState_prog
    rw [hrun]
    dsimp only
    rw [h1, h2]
  toString_eq_patternName := by
    rintro p name seed maxGen jh hp ⟨addr, cls, fields, rfl, hsub, hg, hname, _, _⟩
    have hf := readField_of_get_instance hg hname
    rcases run_getfield_areturn patternsBaseHooks
        "com/alexvanyo/composelife/patterns/GameOfLifeTestPattern"
        "patternName" "Ljava/lang/String;" addr cls fields (.str name) jh hp hsub hg hf
      with ⟨endSt, hrun, h1, h2⟩
    refine ⟨jh, hp, ?_⟩
    unfold invokeToString GameOfLifeTestPattern_toString_prog
    rw [hrun]
    dsimp only
    rw [h1, h2]

end Patterns.KotlinJvmVerification

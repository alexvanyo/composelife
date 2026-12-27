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
import JvmSemantics
import KotlinJvmBytecode

namespace Patterns.KotlinJvmVerification

open Patterns.Model
open Patterns.JvmVerification
open Patterns.KotlinJvmBytecode

set_option maxRecDepth 4000

local instance : Jvm.HasDefaultIsZero patternsBaseHooks := ⟨rfl⟩

/-!
# JVM Bytecode Equivalence for All 7 `StillLifePattern` Objects (35 methods)

Covers `<init>`, `toString`, `hashCode`, `equals`, and `<clinit>` for:
`BeeHivePattern`, `BlockPattern`, `EmptyPattern`, `HatPattern`,
`HoneycombPattern`, `PondPattern`, and `TubPattern`.
-/

-- =========================================================================
-- EmptyPattern (5 methods)
-- =========================================================================

theorem emptyPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsEmptyPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 50 EmptyPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Empty") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells emptySpec.seedCells))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 50) := by
  dsimp only
  jvm_prove

theorem emptyPattern_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsEmptyPattern [])
    let (a1, h2) := h1.allocFast (.instance clsEmptyPattern [])
    let (a2, h3) := h2.allocFast (.instance clsBlockPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 EmptyPattern_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.str "EmptyPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 EmptyPattern_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 2386828398, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 EmptyPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 EmptyPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 EmptyPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 EmptyPattern_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsEmptyPattern "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

-- =========================================================================
-- BlockPattern (5 methods)
-- =========================================================================

theorem blockPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsBlockPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 50 BlockPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Block") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells blockSpec.seedCells))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 50) := by
  dsimp only
  jvm_prove

theorem blockPattern_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsBlockPattern [])
    let (a1, h2) := h1.allocFast (.instance clsBlockPattern [])
    let (a2, h3) := h2.allocFast (.instance clsTubPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 BlockPattern_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.str "BlockPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 BlockPattern_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 1730491694, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BlockPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BlockPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BlockPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BlockPattern_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsBlockPattern "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

-- =========================================================================
-- TubPattern (5 methods)
-- =========================================================================

theorem tubPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsTubPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 50 TubPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Tub") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells tubSpec.seedCells))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 50) := by
  dsimp only
  jvm_prove

theorem tubPattern_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsTubPattern [])
    let (a1, h2) := h1.allocFast (.instance clsTubPattern [])
    let (a2, h3) := h2.allocFast (.instance clsBlockPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 TubPattern_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.str "TubPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 TubPattern_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 1623567354, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 TubPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 TubPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 TubPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 TubPattern_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsTubPattern "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

-- =========================================================================
-- BeeHivePattern (5 methods)
-- =========================================================================

theorem beeHivePattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsBeeHivePattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 50 BeeHivePattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Bee-hive") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells beeHiveSpec.seedCells))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 50) := by
  dsimp only
  jvm_prove

theorem beeHivePattern_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsBeeHivePattern [])
    let (a1, h2) := h1.allocFast (.instance clsBeeHivePattern [])
    let (a2, h3) := h2.allocFast (.instance clsPondPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 BeeHivePattern_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.str "BeeHivePattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 BeeHivePattern_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 3576314953, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BeeHivePattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BeeHivePattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BeeHivePattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BeeHivePattern_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsBeeHivePattern "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

-- =========================================================================
-- PondPattern (5 methods)
-- =========================================================================

theorem pondPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsPondPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 50 PondPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Pond") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells pondSpec.seedCells))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 50) := by
  dsimp only
  jvm_prove

theorem pondPattern_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsPondPattern [])
    let (a1, h2) := h1.allocFast (.instance clsPondPattern [])
    let (a2, h3) := h2.allocFast (.instance clsHatPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 PondPattern_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.str "PondPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 PondPattern_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 398570896, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 PondPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 PondPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 PondPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 PondPattern_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsPondPattern "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

-- =========================================================================
-- HatPattern (5 methods)
-- =========================================================================

theorem hatPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsHatPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 50 HatPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Hat") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells hatSpec.seedCells))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 50) := by
  dsimp only
  jvm_prove

theorem hatPattern_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsHatPattern [])
    let (a1, h2) := h1.allocFast (.instance clsHatPattern [])
    let (a2, h3) := h2.allocFast (.instance clsHoneycombPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 HatPattern_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.str "HatPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 HatPattern_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 2781927968, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 HatPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 HatPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 HatPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 HatPattern_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsHatPattern "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

-- =========================================================================
-- HoneycombPattern (5 methods)
-- =========================================================================

theorem honeycombPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsHoneycombPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 50 HoneycombPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Honeycomb") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells honeycombSpec.seedCells))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 50) := by
  dsimp only
  jvm_prove

theorem honeycombPattern_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsHoneycombPattern [])
    let (a1, h2) := h1.allocFast (.instance clsHoneycombPattern [])
    let (a2, h3) := h2.allocFast (.instance clsEmptyPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 HoneycombPattern_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.str "HoneycombPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 HoneycombPattern_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 2446754975, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 HoneycombPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 HoneycombPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 HoneycombPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 HoneycombPattern_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsHoneycombPattern "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

end Patterns.KotlinJvmVerification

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

open ComposeLife.Algorithm.Model
open Patterns.Model
open Patterns.JvmVerification
open Patterns.KotlinJvmBytecode

set_option maxRecDepth 4000

local instance : Jvm.HasDefaultIsZero patternsBaseHooks := ⟨rfl⟩

/-!
# JVM Bytecode Equivalence for Spaceships, Methuselahs & Other Patterns (40 methods)

Covers `<init>`, `toString`, `hashCode`, `equals`, and `<clinit>` for:
- Spaceships: `GliderPattern`, `LightweightSpaceshipPattern` (10 methods)
- Methuselahs: `BlomPattern`, `Pattern52448M`, `RPentominoPattern` (15 methods)
- Other patterns: `GosperGliderGunPattern`, `SingleCellPattern`, `SixLongLinePattern` (15 methods)
-/

-- =========================================================================
-- GliderPattern (5 methods)
-- =========================================================================

theorem gliderPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsGliderPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 200 GliderPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Glider") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells gliderSpec.seedCells))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 100) := by
  dsimp only
  jvm_prove

theorem gliderPattern_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsGliderPattern [])
    let (a1, h2) := h1.allocFast (.instance clsGliderPattern [])
    let (a2, h3) := h2.allocFast (.instance clsLightweightSpaceshipPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 GliderPattern_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.str "GliderPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 GliderPattern_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 1268501464, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GliderPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GliderPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GliderPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GliderPattern_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsGliderPattern "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

-- =========================================================================
-- LightweightSpaceshipPattern (5 methods)
-- =========================================================================

theorem lightweightSpaceshipPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsLightweightSpaceshipPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 200 LightweightSpaceshipPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Lightweight Spaceship") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells lightweightSpaceshipSpec.seedCells))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 100) := by
  dsimp only
  jvm_prove

theorem lightweightSpaceshipPattern_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsLightweightSpaceshipPattern [])
    let (a1, h2) := h1.allocFast (.instance clsLightweightSpaceshipPattern [])
    let (a2, h3) := h2.allocFast (.instance clsGliderPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 LightweightSpaceshipPattern_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) =
      some (.str "LightweightSpaceshipPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 LightweightSpaceshipPattern_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 1427382737, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 LightweightSpaceshipPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 LightweightSpaceshipPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 LightweightSpaceshipPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 LightweightSpaceshipPattern_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsLightweightSpaceshipPattern "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

-- =========================================================================
-- BlomPattern (5 methods)
-- =========================================================================

theorem blomPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsBlomPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 80 BlomPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Blom") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lifespan" = some (.i32 23314) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 23314) := by
  dsimp only
  jvm_prove

theorem blomPattern_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsBlomPattern [])
    let (a1, h2) := h1.allocFast (.instance clsBlomPattern [])
    let (a2, h3) := h2.allocFast (.instance clsPattern52448M [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 BlomPattern_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.str "BlomPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 BlomPattern_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 1368563325, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BlomPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BlomPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BlomPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BlomPattern_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsBlomPattern "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

-- =========================================================================
-- Pattern52448M (5 methods)
-- =========================================================================

theorem pattern52448M_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsPattern52448M [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 80 Pattern52448M_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "52448M") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lifespan" = some (.i32 52448) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 52448) := by
  dsimp only
  jvm_prove

theorem pattern52448M_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsPattern52448M [])
    let (a1, h2) := h1.allocFast (.instance clsPattern52448M [])
    let (a2, h3) := h2.allocFast (.instance clsRPentominoPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 Pattern52448M_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.str "Pattern52448M", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 Pattern52448M_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 3894770615, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 Pattern52448M_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 Pattern52448M_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 Pattern52448M_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 Pattern52448M_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsPattern52448M "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

-- =========================================================================
-- RPentominoPattern (5 methods)
-- =========================================================================

theorem rPentominoPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsRPentominoPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 120 RPentominoPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "R-pentomino") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lifespan" = some (.i32 1103) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 1103) := by
  dsimp only
  jvm_prove

theorem rPentominoPattern_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsRPentominoPattern [])
    let (a1, h2) := h1.allocFast (.instance clsRPentominoPattern [])
    let (a2, h3) := h2.allocFast (.instance clsBlomPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 RPentominoPattern_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.str "RPentominoPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 RPentominoPattern_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 3819433766, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 RPentominoPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 RPentominoPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 RPentominoPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 RPentominoPattern_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsRPentominoPattern "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

-- =========================================================================
-- GosperGliderGunPattern (5 methods)
-- =========================================================================

/-- `GosperGliderGunPattern.<init>` parses the exact 36-cell Gosper Glider Gun seed matching
`ComposeLife.Algorithm.Model.gosperGliderGunCells` and registers 2 RLE follow-up generations. -/
theorem gosperGliderGunPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsGosperGliderGunPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 120 GosperGliderGunPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Gosper glider gun") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells gosperGliderGunCells))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 2) := by
  dsimp only
  jvm_prove

theorem gosperGliderGunPattern_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsGosperGliderGunPattern [])
    let (a1, h2) := h1.allocFast (.instance clsGosperGliderGunPattern [])
    let (a2, h3) := h2.allocFast (.instance clsSingleCellPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 GosperGliderGunPattern_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) =
      some (.str "GosperGliderGunPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 GosperGliderGunPattern_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 2013780346, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GosperGliderGunPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GosperGliderGunPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GosperGliderGunPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GosperGliderGunPattern_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsGosperGliderGunPattern "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

-- =========================================================================
-- SingleCellPattern (5 methods)
-- =========================================================================

theorem singleCellPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsSingleCellPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 1200 SingleCellPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Single cell") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells [(0, 0)]))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 50) := by
  dsimp only
  jvm_prove

theorem singleCellPattern_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsSingleCellPattern [])
    let (a1, h2) := h1.allocFast (.instance clsSingleCellPattern [])
    let (a2, h3) := h2.allocFast (.instance clsSixLongLinePattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 SingleCellPattern_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.str "SingleCellPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 SingleCellPattern_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 3612772955, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 SingleCellPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 SingleCellPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 SingleCellPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 SingleCellPattern_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsSingleCellPattern "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

-- =========================================================================
-- SixLongLinePattern (5 methods)
-- =========================================================================

theorem sixLongLinePattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsSixLongLinePattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 1500 SixLongLinePattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Six long line") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 61) := by
  dsimp only
  jvm_prove

theorem sixLongLinePattern_toString_hashCode_equals_clinit_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsSixLongLinePattern [])
    let (a1, h2) := h1.allocFast (.instance clsSixLongLinePattern [])
    let (a2, h3) := h2.allocFast (.instance clsSingleCellPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 SixLongLinePattern_toString_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.str "SixLongLinePattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 SixLongLinePattern_hashCode_prog
      (initPatternsJvmState [(0, .heapRef a0)] {} h3) = some (.i32 693727817, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 SixLongLinePattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 SixLongLinePattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 SixLongLinePattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 SixLongLinePattern_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsSixLongLinePattern "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  jvm_prove

end Patterns.KotlinJvmVerification

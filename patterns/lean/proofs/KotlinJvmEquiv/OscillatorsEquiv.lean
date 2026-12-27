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
# JVM Bytecode Equivalence for Oscillators & Oscillator SealedEnum (53 methods)

Covers all methods of:
- `BeaconPattern` (5 methods)
- `BlinkerPattern` (5 methods)
- `PulsarPattern` (5 methods)
- `ToadPattern` (5 methods)
- `OscillatorPatterns_desktopKt` (2 methods: `get_values`, `get_values$annotations`)
- `OscillatorPatternEnum` (6 methods)
- `OscillatorPatternSealedEnum$WhenMappings` (1 method)
- `OscillatorPatternSealedEnum` (17 methods)
- `OscillatorPattern_SealedEnumKt` (7 methods)

Discharges `ComposeLife.Patterns.Contract.OscillatorPatternContract` for `:ui-app`.
-/

/-- Helper heap with all 4 concrete oscillator singletons, `OscillatorPatternEnum` constants,
`OscillatorPatternSealedEnum.INSTANCE`, `values$delegate`, and `WhenMappings.$EnumSwitchMapping$0`
initialized (matching JVM class initialization). -/
def initializedOscillatorHeap : Jvm.JvmHeap PatternsExt :=
  let h0 : Jvm.JvmHeap PatternsExt := {}
  let (aBeacon, h1) := h0.allocFast (.instance clsBeaconPattern [])
  let h1 := (initOscillatorObj? h1 aBeacon beaconSpec).getD h1
  let h1 := h1.setStatic clsBeaconPattern "INSTANCE" (.heapRef aBeacon)
  let (aBlinker, h2) := h1.allocFast (.instance clsBlinkerPattern [])
  let h2 := (initOscillatorObj? h2 aBlinker blinkerSpec).getD h2
  let h2 := h2.setStatic clsBlinkerPattern "INSTANCE" (.heapRef aBlinker)
  let (aPulsar, h3) := h2.allocFast (.instance clsPulsarPattern [])
  let h3 := (initOscillatorObj? h3 aPulsar pulsarSpec).getD h3
  let h3 := h3.setStatic clsPulsarPattern "INSTANCE" (.heapRef aPulsar)
  let (aToad, h4) := h3.allocFast (.instance clsToadPattern [])
  let h4 := (initOscillatorObj? h4 aToad toadSpec).getD h4
  let h4 := h4.setStatic clsToadPattern "INSTANCE" (.heapRef aToad)
  let (eBeacon, h5) := h4.allocFast (.instance clsOscillatorPatternEnum
    [("name", .str "BeaconPattern"), ("ordinal", .i32 0)])
  let (eBlinker, h6) := h5.allocFast (.instance clsOscillatorPatternEnum
    [("name", .str "BlinkerPattern"), ("ordinal", .i32 1)])
  let (ePulsar, h7) := h6.allocFast (.instance clsOscillatorPatternEnum
    [("name", .str "PulsarPattern"), ("ordinal", .i32 2)])
  let (eToad, h8) := h7.allocFast (.instance clsOscillatorPatternEnum
    [("name", .str "ToadPattern"), ("ordinal", .i32 3)])
  let h8 := h8.setStatic clsOscillatorPatternEnum "BeaconPattern" (.heapRef eBeacon)
  let h8 := h8.setStatic clsOscillatorPatternEnum "BlinkerPattern" (.heapRef eBlinker)
  let h8 := h8.setStatic clsOscillatorPatternEnum "PulsarPattern" (.heapRef ePulsar)
  let h8 := h8.setStatic clsOscillatorPatternEnum "ToadPattern" (.heapRef eToad)
  let (valsArr, h9) := h8.allocFast (.objArray clsOscillatorPatternEnum
    #[.heapRef eBeacon, .heapRef eBlinker, .heapRef ePulsar, .heapRef eToad])
  let h9 := h9.setStatic clsOscillatorPatternEnum "$VALUES" (.heapRef valsArr)
  let h9 := h9.setStatic clsOscillatorPatternEnum "$ENTRIES" (.ext (.enumEntries valsArr))
  let (wmArr, h10) := h9.allocFast (.intArray #[1, 2, 3, 4])
  let h10 := h10.setStatic clsOscillatorPatternWhenMappings "$EnumSwitchMapping$0" (.heapRef wmArr)
  let (seAddr, h11) := h10.allocFast (.instance clsOscillatorPatternSealedEnum [])
  let h11 := h11.setStatic clsOscillatorPatternSealedEnum "INSTANCE" (.heapRef seAddr)
  let h11 := h11.setStatic clsOscillatorPatternSealedEnum "values$delegate"
    (.ext (.lazyDelegate "PUBLICATION" clsOscillatorPatternSealedEnum))
  let (compAddr, h12) := h11.allocFast (.instance clsOscillatorPatternCompanion [])
  h12.setStatic clsOscillatorPattern "Companion" (.heapRef compAddr)

/-- Helper: extract the `CellWindowRect` fields from a heap-allocated `IntRect` value. -/
def readIntRect? (jh : Jvm.JvmHeap PatternsExt) (v : PatternsVal) : Option CellWindowRect :=
  match jh.readField? v "left", jh.readField? v "top",
        jh.readField? v "right", jh.readField? v "bottom" with
  | some (.i32 l), some (.i32 t), some (.i32 r), some (.i32 b) =>
    some { left := l.toInt32.toInt, top := t.toInt32.toInt,
           right := r.toInt32.toInt, bottom := b.toInt32.toInt }
  | _, _, _, _ => none

-- =========================================================================
-- BeaconPattern (5 methods)
-- =========================================================================

theorem beaconPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsBeaconPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 80 BeaconPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Beacon") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells beaconSpec.seedCells))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "period" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 50) ∧
      (endSt.jvmHeap.readField? (.heapRef 0) "boundingBox" >>= readIntRect? endSt.jvmHeap) =
        some beaconSpec.boundingBox := by
  try dsimp only
  jvm_prove

theorem beaconPattern_toString_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 BeaconPattern_toString_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} {}) = some (.str "BeaconPattern", endSt) := by
  try dsimp only
  jvm_prove

theorem beaconPattern_hashCode_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 BeaconPattern_hashCode_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} {}) = some (.i32 4243177761, endSt) := by
  try dsimp only
  jvm_prove

theorem beaconPattern_equals_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsBeaconPattern [])
    let (a1, h2) := h1.allocFast (.instance clsBeaconPattern [])
    let (a2, h3) := h2.allocFast (.instance clsBlinkerPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BeaconPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BeaconPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BeaconPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) := by
  try dsimp only
  jvm_prove

theorem beaconPattern_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 20 BeaconPattern_clinit_prog
        (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsBeaconPattern "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "period" = some (.i32 2) := by
  try dsimp only
  jvm_prove

-- =========================================================================
-- BlinkerPattern (5 methods)
-- =========================================================================

theorem blinkerPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsBlinkerPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 80 BlinkerPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Blinker") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells blinkerSpec.seedCells))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "period" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 50) ∧
      (endSt.jvmHeap.readField? (.heapRef 0) "boundingBox" >>= readIntRect? endSt.jvmHeap) =
        some blinkerSpec.boundingBox := by
  try dsimp only
  jvm_prove

theorem blinkerPattern_toString_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 BlinkerPattern_toString_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} {}) = some (.str "BlinkerPattern", endSt) := by
  try dsimp only
  jvm_prove

theorem blinkerPattern_hashCode_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 BlinkerPattern_hashCode_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} {}) = some (.i32 3924775538, endSt) := by
  try dsimp only
  jvm_prove

theorem blinkerPattern_equals_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsBlinkerPattern [])
    let (a1, h2) := h1.allocFast (.instance clsBlinkerPattern [])
    let (a2, h3) := h2.allocFast (.instance clsToadPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BlinkerPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BlinkerPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 BlinkerPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) := by
  try dsimp only
  jvm_prove

theorem blinkerPattern_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 20 BlinkerPattern_clinit_prog
        (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsBlinkerPattern "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "period" = some (.i32 2) := by
  try dsimp only
  jvm_prove

-- =========================================================================
-- PulsarPattern (5 methods)
-- =========================================================================

theorem pulsarPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsPulsarPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 100 PulsarPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Pulsar") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells pulsarSpec.seedCells))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "period" = some (.i32 3) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 50) ∧
      (endSt.jvmHeap.readField? (.heapRef 0) "boundingBox" >>= readIntRect? endSt.jvmHeap) =
        some pulsarSpec.boundingBox := by
  try dsimp only
  jvm_prove

theorem pulsarPattern_toString_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 PulsarPattern_toString_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} {}) = some (.str "PulsarPattern", endSt) := by
  try dsimp only
  jvm_prove

theorem pulsarPattern_hashCode_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 PulsarPattern_hashCode_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} {}) = some (.i32 2975847368, endSt) := by
  try dsimp only
  jvm_prove

theorem pulsarPattern_equals_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsPulsarPattern [])
    let (a1, h2) := h1.allocFast (.instance clsPulsarPattern [])
    let (a2, h3) := h2.allocFast (.instance clsBeaconPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 PulsarPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 PulsarPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 PulsarPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) := by
  try dsimp only
  jvm_prove

theorem pulsarPattern_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 20 PulsarPattern_clinit_prog
        (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsPulsarPattern "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "period" = some (.i32 3) := by
  try dsimp only
  jvm_prove

-- =========================================================================
-- ToadPattern (5 methods)
-- =========================================================================

theorem toadPattern_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsToadPattern [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 80 ToadPattern_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternName" = some (.str "Toad") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "seedCellState" =
        some (.ext (.cellState (.cells toadSpec.seedCells))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "period" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxGenerationCellState" = some (.i32 50) ∧
      (endSt.jvmHeap.readField? (.heapRef 0) "boundingBox" >>= readIntRect? endSt.jvmHeap) =
        some toadSpec.boundingBox := by
  try dsimp only
  jvm_prove

theorem toadPattern_toString_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 ToadPattern_toString_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} {}) = some (.str "ToadPattern", endSt) := by
  try dsimp only
  jvm_prove

theorem toadPattern_hashCode_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 ToadPattern_hashCode_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} {}) = some (.i32 3822771591, endSt) := by
  try dsimp only
  jvm_prove

theorem toadPattern_equals_equiv :
    let (a0, h1) := ({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsToadPattern [])
    let (a1, h2) := h1.allocFast (.instance clsToadPattern [])
    let (a2, h3) := h2.allocFast (.instance clsPulsarPattern [])
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 ToadPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a0)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 ToadPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a1)] {} h3) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 ToadPattern_equals_prog
      (initPatternsJvmState [(0, .heapRef a0), (1, .heapRef a2)] {} h3) = some (.i32 0, endSt)) := by
  try dsimp only
  jvm_prove

theorem toadPattern_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 20 ToadPattern_clinit_prog
        (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsToadPattern "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "period" = some (.i32 2) := by
  try dsimp only
  jvm_prove

-- =========================================================================
-- OscillatorPatterns_desktopKt (2 methods)
-- =========================================================================

/-- `OscillatorPatterns_desktopKt.get_values(OscillatorPattern.Companion)` returns the exact
complete 4-element list `[BeaconPattern, BlinkerPattern, PulsarPattern, ToadPattern]`. -/
theorem oscillatorPatterns_desktopKt_get_values_equiv :
    let jh := initializedOscillatorHeap
    let comp := (jh.getStatic? clsOscillatorPattern "Companion").getD .null
    ∃ listAddr endSt,
      Jvm.runJvmRes patternsBaseHooks 20 OscillatorPatterns_desktopKt_get_values_prog
        (initPatternsJvmState [(0, comp)] {} jh) = some (.heapRef listAddr, endSt) ∧
      (getListElems? endSt.jvmHeap (.heapRef listAddr)).map
        (fun arr => arr.toList.filterMap (getInstanceClass? endSt.jvmHeap)) =
        some [clsBeaconPattern, clsBlinkerPattern, clsPulsarPattern, clsToadPattern] := by
  refine ⟨initializedOscillatorHeap.objects.size + 1, ?_⟩
  try dsimp only
  jvm_prove

theorem oscillatorPatterns_desktopKt_get_values_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 5 OscillatorPatterns_desktopKt_get_values_annotations_prog
        (initPatternsJvmState [] {} {}) = some (.unit, endSt) := by
  try dsimp only
  jvm_prove

-- =========================================================================
-- OscillatorPatternEnum (6 methods)
-- =========================================================================

theorem oscillatorPatternEnum_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsOscillatorPatternEnum [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 15 OscillatorPatternEnum_init_prog
        (initPatternsJvmState [(0, .heapRef 0), (1, .str "BlinkerPattern"), (2, .i32 1)] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str "BlinkerPattern") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "ordinal" = some (.i32 1) := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternEnum_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 100 OscillatorPatternEnum_clinit_prog
        (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      (endSt.jvmHeap.getStatic? clsOscillatorPatternEnum "BeaconPattern" >>=
        fun v => endSt.jvmHeap.readField? v "ordinal") = some (.i32 0) ∧
      (endSt.jvmHeap.getStatic? clsOscillatorPatternEnum "BlinkerPattern" >>=
        fun v => endSt.jvmHeap.readField? v "ordinal") = some (.i32 1) ∧
      (endSt.jvmHeap.getStatic? clsOscillatorPatternEnum "PulsarPattern" >>=
        fun v => endSt.jvmHeap.readField? v "ordinal") = some (.i32 2) ∧
      (endSt.jvmHeap.getStatic? clsOscillatorPatternEnum "ToadPattern" >>=
        fun v => endSt.jvmHeap.readField? v "ordinal") = some (.i32 3) := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternEnum__values_equiv :
    let jh := initializedOscillatorHeap
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternEnum__values_prog
        (initPatternsJvmState [] {} jh) = some (.heapRef jh.objects.size, endSt) ∧
      (match endSt.jvmHeap.get? jh.objects.size with
       | some (.objArray _ elems) => elems.size
       | _ => 0) = 4 := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternEnum_values_equiv :
    let jh := initializedOscillatorHeap
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 20 OscillatorPatternEnum_values_prog
        (initPatternsJvmState [] {} jh) = some (.heapRef jh.objects.size, endSt) ∧
      (match endSt.jvmHeap.get? jh.objects.size with
       | some (.objArray _ elems) => elems.size
       | _ => 0) = 4 := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternEnum_valueOf_equiv :
    let jh := initializedOscillatorHeap
    let eBlinker := (jh.getStatic? clsOscillatorPatternEnum "BlinkerPattern").getD .null
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 20 OscillatorPatternEnum_valueOf_prog
        (initPatternsJvmState [(0, .str "BlinkerPattern")] {} jh) = some (eBlinker, endSt) := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternEnum_getEntries_equiv :
    let jh := initializedOscillatorHeap
    let entries := (jh.getStatic? clsOscillatorPatternEnum "$ENTRIES").getD .null
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 OscillatorPatternEnum_getEntries_prog
        (initPatternsJvmState [] {} jh) = some (entries, endSt) := by
  try dsimp only
  jvm_prove

-- =========================================================================
-- OscillatorPatternSealedEnum$WhenMappings & OscillatorPatternSealedEnum (18 methods)
-- =========================================================================

theorem oscillatorPatternSealedEnum_WhenMappings_clinit_equiv :
    let jh := initializedOscillatorHeap
    ∃ endSt,
      Jvm.runJvmResWithHandlers patternsBaseHooks
        OscillatorPatternSealedEnum_WhenMappings_clinit_handlers (fun _ _ => none) 100
        OscillatorPatternSealedEnum_WhenMappings_clinit_prog
        (initPatternsJvmState [] {} jh) = some (.returned .unit, endSt) ∧
      (match endSt.jvmHeap.getStatic? clsOscillatorPatternWhenMappings "$EnumSwitchMapping$0" with
       | some (.heapRef a) =>
         match endSt.jvmHeap.get? a with
         | some (.intArray arr) => arr.toList
         | _ => []
       | _ => []) = [1, 2, 3, 4] := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternSealedEnum_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsOscillatorPatternSealedEnum [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 10 OscillatorPatternSealedEnum_init_prog
        (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternSealedEnum_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 30 OscillatorPatternSealedEnum_clinit_prog
        (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsOscillatorPatternSealedEnum "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsOscillatorPatternSealedEnum "values$delegate" =
        some (.ext (.lazyDelegate "PUBLICATION" clsOscillatorPatternSealedEnum)) := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternSealedEnum_values_delegate_lambda_0_equiv :
    let jh := initializedOscillatorHeap
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_values_delegate_lambda_0_prog
        (initPatternsJvmState [] {} jh) = some (.heapRef (jh.objects.size + 1), endSt) ∧
      (getListElems? endSt.jvmHeap (.heapRef (jh.objects.size + 1))).map
        (fun arr => arr.toList.filterMap (getInstanceClass? endSt.jvmHeap)) =
        some [clsBeaconPattern, clsBlinkerPattern, clsPulsarPattern, clsToadPattern] := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternSealedEnum_getValues_equiv :
    let jh := initializedOscillatorHeap
    let se := (jh.getStatic? clsOscillatorPatternSealedEnum "INSTANCE").getD .null
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 20 OscillatorPatternSealedEnum_getValues_prog
        (initPatternsJvmState [(0, se)] {} jh) = some (.heapRef (jh.objects.size + 1), endSt) ∧
      (getListElems? endSt.jvmHeap (.heapRef (jh.objects.size + 1))).map
        (fun arr => arr.toList.filterMap (getInstanceClass? endSt.jvmHeap)) =
        some [clsBeaconPattern, clsBlinkerPattern, clsPulsarPattern, clsToadPattern] := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternSealedEnum_getEnumClass_equiv :
    let jh := initializedOscillatorHeap
    let se := (jh.getStatic? clsOscillatorPatternSealedEnum "INSTANCE").getD .null
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 15 OscillatorPatternSealedEnum_getEnumClass_prog
        (initPatternsJvmState [(0, se)] {} jh) =
        some (.ext (.kClass clsOscillatorPatternEnum), endSt) := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternSealedEnum_ordinalOf_equiv :
    let jh := initializedOscillatorHeap
    let se := (jh.getStatic? clsOscillatorPatternSealedEnum "INSTANCE").getD .null
    let b0 := (jh.getStatic? clsBeaconPattern "INSTANCE").getD .null
    let b1 := (jh.getStatic? clsBlinkerPattern "INSTANCE").getD .null
    let b2 := (jh.getStatic? clsPulsarPattern "INSTANCE").getD .null
    let b3 := (jh.getStatic? clsToadPattern "INSTANCE").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_ordinalOf_prog
      (initPatternsJvmState [(0, se), (1, b0)] {} jh) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_ordinalOf_prog
      (initPatternsJvmState [(0, se), (1, b1)] {} jh) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_ordinalOf_prog
      (initPatternsJvmState [(0, se), (1, b2)] {} jh) = some (.i32 2, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_ordinalOf_prog
      (initPatternsJvmState [(0, se), (1, b3)] {} jh) = some (.i32 3, endSt)) := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternSealedEnum_nameOf_equiv :
    let jh := initializedOscillatorHeap
    let se := (jh.getStatic? clsOscillatorPatternSealedEnum "INSTANCE").getD .null
    let b0 := (jh.getStatic? clsBeaconPattern "INSTANCE").getD .null
    let b1 := (jh.getStatic? clsBlinkerPattern "INSTANCE").getD .null
    let b2 := (jh.getStatic? clsPulsarPattern "INSTANCE").getD .null
    let b3 := (jh.getStatic? clsToadPattern "INSTANCE").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_nameOf_prog
      (initPatternsJvmState [(0, se), (1, b0)] {} jh) = some (.str "BeaconPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_nameOf_prog
      (initPatternsJvmState [(0, se), (1, b1)] {} jh) = some (.str "BlinkerPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_nameOf_prog
      (initPatternsJvmState [(0, se), (1, b2)] {} jh) = some (.str "PulsarPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_nameOf_prog
      (initPatternsJvmState [(0, se), (1, b3)] {} jh) = some (.str "ToadPattern", endSt)) := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternSealedEnum_valueOf_equiv :
    let jh := initializedOscillatorHeap
    let se := (jh.getStatic? clsOscillatorPatternSealedEnum "INSTANCE").getD .null
    let b0 := (jh.getStatic? clsBeaconPattern "INSTANCE").getD .null
    let b1 := (jh.getStatic? clsBlinkerPattern "INSTANCE").getD .null
    let b2 := (jh.getStatic? clsPulsarPattern "INSTANCE").getD .null
    let b3 := (jh.getStatic? clsToadPattern "INSTANCE").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 50 OscillatorPatternSealedEnum_valueOf_prog
      (initPatternsJvmState [(0, se), (1, .str "BeaconPattern")] {} jh) = some (b0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 50 OscillatorPatternSealedEnum_valueOf_prog
      (initPatternsJvmState [(0, se), (1, .str "BlinkerPattern")] {} jh) = some (b1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 50 OscillatorPatternSealedEnum_valueOf_prog
      (initPatternsJvmState [(0, se), (1, .str "PulsarPattern")] {} jh) = some (b2, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 50 OscillatorPatternSealedEnum_valueOf_prog
      (initPatternsJvmState [(0, se), (1, .str "ToadPattern")] {} jh) = some (b3, endSt)) := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternSealedEnum_valueOf_unknown_throws_equiv :
    let jh := initializedOscillatorHeap
    let se := (jh.getStatic? clsOscillatorPatternSealedEnum "INSTANCE").getD .null
    ∃ endSt,
      Jvm.runJvmResWithHandlers patternsBaseHooks [] (fun _ _ => none) 50
        OscillatorPatternSealedEnum_valueOf_prog
        (initPatternsJvmState [(0, se), (1, .str "Unknown")] {} jh) =
        some (.thrown (.heapRef jh.objects.size), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef jh.objects.size) "message" =
        some (.str "No sealed enum constant Unknown") := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternSealedEnum_sealedObjectToEnum_equiv :
    let jh := initializedOscillatorHeap
    let se := (jh.getStatic? clsOscillatorPatternSealedEnum "INSTANCE").getD .null
    let b0 := (jh.getStatic? clsBeaconPattern "INSTANCE").getD .null
    let b1 := (jh.getStatic? clsBlinkerPattern "INSTANCE").getD .null
    let b2 := (jh.getStatic? clsPulsarPattern "INSTANCE").getD .null
    let b3 := (jh.getStatic? clsToadPattern "INSTANCE").getD .null
    let e0 := (jh.getStatic? clsOscillatorPatternEnum "BeaconPattern").getD .null
    let e1 := (jh.getStatic? clsOscillatorPatternEnum "BlinkerPattern").getD .null
    let e2 := (jh.getStatic? clsOscillatorPatternEnum "PulsarPattern").getD .null
    let e3 := (jh.getStatic? clsOscillatorPatternEnum "ToadPattern").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_sealedObjectToEnum_prog
      (initPatternsJvmState [(0, se), (1, b0)] {} jh) = some (e0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_sealedObjectToEnum_prog
      (initPatternsJvmState [(0, se), (1, b1)] {} jh) = some (e1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_sealedObjectToEnum_prog
      (initPatternsJvmState [(0, se), (1, b2)] {} jh) = some (e2, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_sealedObjectToEnum_prog
      (initPatternsJvmState [(0, se), (1, b3)] {} jh) = some (e3, endSt)) := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternSealedEnum_enumToSealedObject_equiv :
    let jh := initializedOscillatorHeap
    let se := (jh.getStatic? clsOscillatorPatternSealedEnum "INSTANCE").getD .null
    let b0 := (jh.getStatic? clsBeaconPattern "INSTANCE").getD .null
    let b1 := (jh.getStatic? clsBlinkerPattern "INSTANCE").getD .null
    let b2 := (jh.getStatic? clsPulsarPattern "INSTANCE").getD .null
    let b3 := (jh.getStatic? clsToadPattern "INSTANCE").getD .null
    let e0 := (jh.getStatic? clsOscillatorPatternEnum "BeaconPattern").getD .null
    let e1 := (jh.getStatic? clsOscillatorPatternEnum "BlinkerPattern").getD .null
    let e2 := (jh.getStatic? clsOscillatorPatternEnum "PulsarPattern").getD .null
    let e3 := (jh.getStatic? clsOscillatorPatternEnum "ToadPattern").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_enumToSealedObject_prog
      (initPatternsJvmState [(0, se), (1, e0)] {} jh) = some (b0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_enumToSealedObject_prog
      (initPatternsJvmState [(0, se), (1, e1)] {} jh) = some (b1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_enumToSealedObject_prog
      (initPatternsJvmState [(0, se), (1, e2)] {} jh) = some (b2, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 OscillatorPatternSealedEnum_enumToSealedObject_prog
      (initPatternsJvmState [(0, se), (1, e3)] {} jh) = some (b3, endSt)) := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternSealedEnum_compare_equiv :
    let jh := initializedOscillatorHeap
    let se := (jh.getStatic? clsOscillatorPatternSealedEnum "INSTANCE").getD .null
    let b0 := (jh.getStatic? clsBeaconPattern "INSTANCE").getD .null
    let b2 := (jh.getStatic? clsPulsarPattern "INSTANCE").getD .null
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 15 OscillatorPatternSealedEnum_compare_prog
        (initPatternsJvmState [(0, se), (1, b2), (2, b0)] {} jh) = some (.i32 2, endSt) := by
  try dsimp only
  jvm_prove

theorem oscillatorPatternSealedEnum_bridges_equiv :
    let jh := initializedOscillatorHeap
    let se := (jh.getStatic? clsOscillatorPatternSealedEnum "INSTANCE").getD .null
    let b1 := (jh.getStatic? clsBlinkerPattern "INSTANCE").getD .null
    let b3 := (jh.getStatic? clsToadPattern "INSTANCE").getD .null
    let e1 := (jh.getStatic? clsOscillatorPatternEnum "BlinkerPattern").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 OscillatorPatternSealedEnum_ordinalOf_1_prog
      (initPatternsJvmState [(0, se), (1, b1)] {} jh) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 OscillatorPatternSealedEnum_nameOf_1_prog
      (initPatternsJvmState [(0, se), (1, b1)] {} jh) = some (.str "BlinkerPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 OscillatorPatternSealedEnum_valueOf_1_prog
      (initPatternsJvmState [(0, se), (1, .str "BlinkerPattern")] {} jh) = some (b1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 OscillatorPatternSealedEnum_sealedObjectToEnum_1_prog
      (initPatternsJvmState [(0, se), (1, b1)] {} jh) = some (e1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 OscillatorPatternSealedEnum_enumToSealedObject_1_prog
      (initPatternsJvmState [(0, se), (1, e1)] {} jh) = some (b1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 OscillatorPatternSealedEnum_compare_1_prog
      (initPatternsJvmState [(0, se), (1, b3), (2, b1)] {} jh) = some (.i32 2, endSt)) := by
  try dsimp only
  jvm_prove

-- =========================================================================
-- OscillatorPattern_SealedEnumKt (7 methods)
-- =========================================================================

theorem oscillatorPattern_SealedEnumKt_equiv :
    let jh := initializedOscillatorHeap
    let comp := (jh.getStatic? clsOscillatorPattern "Companion").getD .null
    let se := (jh.getStatic? clsOscillatorPatternSealedEnum "INSTANCE").getD .null
    let b1 := (jh.getStatic? clsBlinkerPattern "INSTANCE").getD .null
    let e1 := (jh.getStatic? clsOscillatorPatternEnum "BlinkerPattern").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 OscillatorPattern_SealedEnumKt_getEnum_prog
      (initPatternsJvmState [(0, b1)] {} jh) = some (e1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 OscillatorPattern_SealedEnumKt_getSealedObject_prog
      (initPatternsJvmState [(0, e1)] {} jh) = some (b1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 OscillatorPattern_SealedEnumKt_getOrdinal_prog
      (initPatternsJvmState [(0, b1)] {} jh) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 OscillatorPattern_SealedEnumKt_getName_prog
      (initPatternsJvmState [(0, b1)] {} jh) = some (.str "BlinkerPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 OscillatorPattern_SealedEnumKt_getValues_prog
      (initPatternsJvmState [(0, comp)] {} jh) = some (.heapRef (jh.objects.size + 1), endSt) ∧
      (getListElems? endSt.jvmHeap (.heapRef (jh.objects.size + 1))).map
        (fun arr => arr.toList.filterMap (getInstanceClass? endSt.jvmHeap)) =
        some [clsBeaconPattern, clsBlinkerPattern, clsPulsarPattern, clsToadPattern]) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 OscillatorPattern_SealedEnumKt_getSealedEnum_prog
      (initPatternsJvmState [(0, comp)] {} jh) = some (se, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 OscillatorPattern_SealedEnumKt_valueOf_prog
      (initPatternsJvmState [(0, comp), (1, .str "BlinkerPattern")] {} jh) = some (b1, endSt)) := by
  try dsimp only
  jvm_prove

-- =========================================================================
-- Discharge of Cross-Module `OscillatorPatternContract` for `:ui-app`
-- =========================================================================

private def classToOscillatorId? : String → Option OscillatorPatternId
  | "com/alexvanyo/composelife/patterns/BeaconPattern" => some .beacon
  | "com/alexvanyo/composelife/patterns/BlinkerPattern" => some .blinker
  | "com/alexvanyo/composelife/patterns/PulsarPattern" => some .pulsar
  | "com/alexvanyo/composelife/patterns/ToadPattern" => some .toad
  | _ => none

private def oscillatorIdToClass : OscillatorPatternId → String
  | .beacon => clsBeaconPattern
  | .blinker => clsBlinkerPattern
  | .pulsar => clsPulsarPattern
  | .toad => clsToadPattern

private def invokeOscGetValues (jh : Jvm.JvmHeap PatternsExt) (hp : PatternsHeap) :
    Option (List OscillatorPatternId × Jvm.JvmHeap PatternsExt × PatternsHeap) :=
  match jh.getStatic? clsOscillatorPattern "Companion" with
  | none => none
  | some comp =>
    match Jvm.runJvmRes patternsBaseHooks 20 OscillatorPatterns_desktopKt_get_values_prog
        (initPatternsJvmState [(0, comp)] hp jh) with
    | some (listVal, endSt) =>
      match getListElems? endSt.jvmHeap listVal with
      | some elems =>
        match elems.toList.mapM (fun v => getInstanceClass? endSt.jvmHeap v >>= classToOscillatorId?) with
        | some ids => some (ids, endSt.jvmHeap, endSt.heap)
        | none => none
      | none => none
    | _ => none

private def invokeOscGetSeedCells (oid : OscillatorPatternId) (jh : Jvm.JvmHeap PatternsExt)
    (hp : PatternsHeap) : Option (List Coord × Jvm.JvmHeap PatternsExt × PatternsHeap) :=
  match jh.getStatic? (oscillatorIdToClass oid) "INSTANCE" with
  | none => none
  | some inst =>
    match Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPattern_getSeedCellState_prog
        (initPatternsJvmState [(0, inst)] hp jh) with
    | some (.ext (.cellState (.cells cs)), endSt) => some (cs, endSt.jvmHeap, endSt.heap)
    | _ => none

private def invokeOscGetBoundingBox (oid : OscillatorPatternId) (jh : Jvm.JvmHeap PatternsExt)
    (hp : PatternsHeap) : Option (CellWindowRect × Jvm.JvmHeap PatternsExt × PatternsHeap) :=
  match jh.getStatic? (oscillatorIdToClass oid) "INSTANCE" with
  | none => none
  | some inst =>
    match Jvm.runJvmRes patternsBaseHooks 10 OscillatorPattern_getBoundingBox_prog
        (initPatternsJvmState [(0, inst)] hp jh) with
    | some (bbVal, endSt) =>
      match readIntRect? endSt.jvmHeap bbVal with
      | some rect => some (rect, endSt.jvmHeap, endSt.heap)
      | none => none
    | _ => none

private def invokeOscGetPeriod (oid : OscillatorPatternId) (jh : Jvm.JvmHeap PatternsExt)
    (hp : PatternsHeap) : Option (Nat × Jvm.JvmHeap PatternsExt × PatternsHeap) :=
  match jh.getStatic? (oscillatorIdToClass oid) "INSTANCE" with
  | none => none
  | some inst =>
    match Jvm.runJvmRes patternsBaseHooks 10 OscillatorPattern_getPeriod_prog
        (initPatternsJvmState [(0, inst)] hp jh) with
    | some (.i32 p, endSt) => some (p.toNat, endSt.jvmHeap, endSt.heap)
    | _ => none

private theorem oscGetValues_run (hp : PatternsHeap) :
    ∃ jh', invokeOscGetValues initializedOscillatorHeap hp = some (allOscillatorIds, jh', hp) := by
  have hrun :
      ∃ endSt,
        Jvm.runJvmRes patternsBaseHooks 20 OscillatorPatterns_desktopKt_get_values_prog
          (initPatternsJvmState
            [(0, (initializedOscillatorHeap.getStatic? clsOscillatorPattern "Companion").getD .null)]
            hp initializedOscillatorHeap) =
          some (.heapRef (initializedOscillatorHeap.objects.size + 1), endSt) ∧
        (getListElems? endSt.jvmHeap (.heapRef (initializedOscillatorHeap.objects.size + 1))).map
          (fun arr => arr.toList.mapM (fun v => getInstanceClass? endSt.jvmHeap v >>= classToOscillatorId?)) =
          some (some allOscillatorIds) ∧
        endSt.heap = hp := by
    jvm_prove
  rcases hrun with ⟨endSt, h1, h2, h3⟩
  have hcomp : initializedOscillatorHeap.getStatic? clsOscillatorPattern "Companion" =
      some ((initializedOscillatorHeap.getStatic? clsOscillatorPattern "Companion").getD .null) := rfl
  refine ⟨endSt.jvmHeap, ?_⟩
  unfold invokeOscGetValues
  rw [hcomp]
  dsimp only
  rw [h1]
  cases hlist : getListElems? endSt.jvmHeap (.heapRef (initializedOscillatorHeap.objects.size + 1)) with
  | none => simp [hlist] at h2
  | some elems =>
    simp only [hlist, Option.map_some, Option.some.injEq] at h2
    dsimp only
    rw [hlist]
    dsimp only
    rw [h2, h3]

private theorem oscGetSeedCells_run (oid : OscillatorPatternId) (hp : PatternsHeap) :
    ∃ jh', invokeOscGetSeedCells oid initializedOscillatorHeap hp =
      some ((oscillatorSpecOf oid).seedCells, jh', hp) := by
  have hrun : ∀ oid : OscillatorPatternId,
      ∃ endSt,
        Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPattern_getSeedCellState_prog
          (initPatternsJvmState
            [(0, (initializedOscillatorHeap.getStatic? (oscillatorIdToClass oid) "INSTANCE").getD .null)]
            hp initializedOscillatorHeap) =
          some (.ext (.cellState (.cells (oscillatorSpecOf oid).seedCells)), endSt) ∧
        endSt.heap = hp := by
    intro o; cases o <;> jvm_prove
  have hinst : initializedOscillatorHeap.getStatic? (oscillatorIdToClass oid) "INSTANCE" =
      some ((initializedOscillatorHeap.getStatic? (oscillatorIdToClass oid) "INSTANCE").getD .null) := by
    cases oid <;> rfl
  rcases hrun oid with ⟨endSt, h1, h2⟩
  refine ⟨endSt.jvmHeap, ?_⟩
  unfold invokeOscGetSeedCells
  rw [hinst]
  dsimp only
  rw [h1]
  dsimp only
  rw [h2]

private theorem oscGetBoundingBox_run (oid : OscillatorPatternId) (hp : PatternsHeap) :
    ∃ jh', invokeOscGetBoundingBox oid initializedOscillatorHeap hp =
      some ((oscillatorSpecOf oid).boundingBox, jh', hp) := by
  have hrun : ∀ oid : OscillatorPatternId,
      ∃ bbVal endSt,
        Jvm.runJvmRes patternsBaseHooks 10 OscillatorPattern_getBoundingBox_prog
          (initPatternsJvmState
            [(0, (initializedOscillatorHeap.getStatic? (oscillatorIdToClass oid) "INSTANCE").getD .null)]
            hp initializedOscillatorHeap) =
          some (bbVal, endSt) ∧
        readIntRect? endSt.jvmHeap bbVal = some (oscillatorSpecOf oid).boundingBox ∧
        endSt.heap = hp := by
    intro o
    cases o with
    | beacon =>
      refine ⟨(initializedOscillatorHeap.readField?
        ((initializedOscillatorHeap.getStatic? clsBeaconPattern "INSTANCE").getD .null) "boundingBox").getD .null, ?_⟩
      jvm_prove
    | blinker =>
      refine ⟨(initializedOscillatorHeap.readField?
        ((initializedOscillatorHeap.getStatic? clsBlinkerPattern "INSTANCE").getD .null) "boundingBox").getD .null, ?_⟩
      jvm_prove
    | pulsar =>
      refine ⟨(initializedOscillatorHeap.readField?
        ((initializedOscillatorHeap.getStatic? clsPulsarPattern "INSTANCE").getD .null) "boundingBox").getD .null, ?_⟩
      jvm_prove
    | toad =>
      refine ⟨(initializedOscillatorHeap.readField?
        ((initializedOscillatorHeap.getStatic? clsToadPattern "INSTANCE").getD .null) "boundingBox").getD .null, ?_⟩
      jvm_prove
  have hinst : initializedOscillatorHeap.getStatic? (oscillatorIdToClass oid) "INSTANCE" =
      some ((initializedOscillatorHeap.getStatic? (oscillatorIdToClass oid) "INSTANCE").getD .null) := by
    cases oid <;> rfl
  rcases hrun oid with ⟨bbVal, endSt, h1, h2, h3⟩
  refine ⟨endSt.jvmHeap, ?_⟩
  unfold invokeOscGetBoundingBox
  rw [hinst]
  dsimp only
  rw [h1]
  dsimp only
  rw [h2, h3]

private theorem oscGetPeriod_run (oid : OscillatorPatternId) (hp : PatternsHeap) :
    ∃ jh', invokeOscGetPeriod oid initializedOscillatorHeap hp =
      some ((oscillatorSpecOf oid).period, jh', hp) := by
  have hrun : ∀ oid : OscillatorPatternId,
      ∃ endSt,
        Jvm.runJvmRes patternsBaseHooks 10 OscillatorPattern_getPeriod_prog
          (initPatternsJvmState
            [(0, (initializedOscillatorHeap.getStatic? (oscillatorIdToClass oid) "INSTANCE").getD .null)]
            hp initializedOscillatorHeap) =
          some (.i32 (oscillatorSpecOf oid).period.toUInt32, endSt) ∧
        endSt.heap = hp := by
    intro o; cases o <;> jvm_prove
  have hinst : initializedOscillatorHeap.getStatic? (oscillatorIdToClass oid) "INSTANCE" =
      some ((initializedOscillatorHeap.getStatic? (oscillatorIdToClass oid) "INSTANCE").getD .null) := by
    cases oid <;> rfl
  rcases hrun oid with ⟨endSt, h1, h2⟩
  refine ⟨endSt.jvmHeap, ?_⟩
  unfold invokeOscGetPeriod
  rw [hinst]
  dsimp only
  rw [h1]
  dsimp only
  rw [h2]
  have hnat : (oscillatorSpecOf oid).period.toUInt32.toNat = (oscillatorSpecOf oid).period := by
    cases oid <;> decide
  rw [hnat]

theorem oscillatorPatternContract_discharged :
    OscillatorPatternContract
      invokeOscGetValues invokeOscGetSeedCells invokeOscGetBoundingBox invokeOscGetPeriod
      (fun jh _ => jh = initializedOscillatorHeap) where
  get_values_exact := by
    rintro jh hp rfl
    rcases oscGetValues_run hp with ⟨jh', h⟩
    exact ⟨jh', hp, h⟩
  getSeedCellState_exact := by
    rintro oid jh hp rfl
    rcases oscGetSeedCells_run oid hp with ⟨jh', h⟩
    exact ⟨jh', hp, h⟩
  getBoundingBox_exact := by
    rintro oid jh hp rfl
    rcases oscGetBoundingBox_run oid hp with ⟨jh', h⟩
    refine ⟨?_, ?_, jh', hp, h⟩ <;> cases oid <;> decide
  getPeriod_exact := by
    rintro oid jh hp rfl
    rcases oscGetPeriod_run oid hp with ⟨jh', h⟩
    refine ⟨?_, jh', hp, h⟩
    cases oid <;> decide

end Patterns.KotlinJvmVerification

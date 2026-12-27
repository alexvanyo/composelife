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

open Patterns.JvmVerification
open Patterns.KotlinJvmBytecode

set_option maxRecDepth 4000

local instance : Jvm.HasDefaultIsZero patternsBaseHooks := ⟨rfl⟩

/-!
# JVM Bytecode Equivalence for `GameOfLifeTestPattern` SealedEnum Classes (31 methods)

Covers all methods of:
- `GameOfLifeTestPatternEnum` (6 methods)
- `GameOfLifeTestPatternSealedEnum$WhenMappings` (1 method)
- `GameOfLifeTestPatternSealedEnum` (17 methods)
- `GameOfLifeTestPattern_SealedEnumKt` (7 methods)
-/

def allTestPatternMembers : List (String × String) :=
  [ (clsGosperGliderGunPattern, "GosperGliderGunPattern"),
    (clsBlomPattern, "BlomPattern"),
    (clsPattern52448M, "Pattern52448M"),
    (clsRPentominoPattern, "RPentominoPattern"),
    (clsBeaconPattern, "BeaconPattern"),
    (clsBlinkerPattern, "BlinkerPattern"),
    (clsPulsarPattern, "PulsarPattern"),
    (clsToadPattern, "ToadPattern"),
    (clsSingleCellPattern, "SingleCellPattern"),
    (clsSixLongLinePattern, "SixLongLinePattern"),
    (clsGliderPattern, "GliderPattern"),
    (clsLightweightSpaceshipPattern, "LightweightSpaceshipPattern"),
    (clsBeeHivePattern, "BeeHivePattern"),
    (clsBlockPattern, "BlockPattern"),
    (clsEmptyPattern, "EmptyPattern"),
    (clsHatPattern, "HatPattern"),
    (clsHoneycombPattern, "HoneycombPattern"),
    (clsPondPattern, "PondPattern"),
    (clsTubPattern, "TubPattern") ]

def initializedAllPatternsHeap : Jvm.JvmHeap PatternsExt :=
  let h1 := allTestPatternMembers.foldl (fun h (cls, _) =>
    let (a, h') := h.allocFast (.instance cls [])
    h'.setStatic cls "INSTANCE" (.heapRef a)) ({} : Jvm.JvmHeap PatternsExt)
  let (enumRefs, h2) := (allTestPatternMembers.zipIdx 0).foldl
    (fun (acc, h) ((_, nm), idx) =>
      let (ea, h') := h.allocFast (.instance clsGameOfLifeTestPatternEnum
        [("name", .str nm), ("ordinal", .i32 idx.toUInt32)])
      let h'' := h'.setStatic clsGameOfLifeTestPatternEnum nm (.heapRef ea)
      (acc.push (.heapRef ea), h''))
    (#[], h1)
  let (valsArr, h3) := h2.allocFast (.objArray clsGameOfLifeTestPatternEnum enumRefs)
  let h3 := h3.setStatic clsGameOfLifeTestPatternEnum "$VALUES" (.heapRef valsArr)
  let h3 := h3.setStatic clsGameOfLifeTestPatternEnum "$ENTRIES" (.ext (.enumEntries valsArr))
  let wmInts : Array UInt32 := Array.ofFn (n := 19) fun i => (i.val + 1).toUInt32
  let (wmArr, h4) := h3.allocFast (.intArray wmInts)
  let h4 := h4.setStatic clsGameOfLifeTestPatternWhenMappings "$EnumSwitchMapping$0" (.heapRef wmArr)
  let (seAddr, h5) := h4.allocFast (.instance clsGameOfLifeTestPatternSealedEnum [])
  let h5 := h5.setStatic clsGameOfLifeTestPatternSealedEnum "INSTANCE" (.heapRef seAddr)
  let h5 := h5.setStatic clsGameOfLifeTestPatternSealedEnum "values$delegate"
    (.ext (.lazyDelegate "PUBLICATION" clsGameOfLifeTestPatternSealedEnum))
  let (compAddr, h6) := h5.allocFast (.instance clsGameOfLifeTestPatternCompanion [])
  h6.setStatic clsGameOfLifeTestPattern "Companion" (.heapRef compAddr)

-- =========================================================================
-- GameOfLifeTestPatternEnum (6 methods)
-- =========================================================================

theorem gameOfLifeTestPatternEnum_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsGameOfLifeTestPatternEnum [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 15 GameOfLifeTestPatternEnum_init_prog
        (initPatternsJvmState [(0, .heapRef 0), (1, .str "BlinkerPattern"), (2, .i32 5)] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str "BlinkerPattern") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "ordinal" = some (.i32 5) := by
  try dsimp only
  jvm_prove

theorem gameOfLifeTestPatternEnum_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 200 GameOfLifeTestPatternEnum_clinit_prog
        (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      (endSt.jvmHeap.getStatic? clsGameOfLifeTestPatternEnum "GosperGliderGunPattern" >>=
        fun v => endSt.jvmHeap.readField? v "ordinal") = some (.i32 0) ∧
      (endSt.jvmHeap.getStatic? clsGameOfLifeTestPatternEnum "BlinkerPattern" >>=
        fun v => endSt.jvmHeap.readField? v "ordinal") = some (.i32 5) ∧
      (endSt.jvmHeap.getStatic? clsGameOfLifeTestPatternEnum "TubPattern" >>=
        fun v => endSt.jvmHeap.readField? v "ordinal") = some (.i32 18) := by
  try dsimp only
  jvm_prove

theorem gameOfLifeTestPatternEnum_values_and_entries_equiv :
    let jh := initializedAllPatternsHeap
    let eBlinker := (jh.getStatic? clsGameOfLifeTestPatternEnum "BlinkerPattern").getD .null
    let entries := (jh.getStatic? clsGameOfLifeTestPatternEnum "$ENTRIES").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 150 GameOfLifeTestPatternEnum__values_prog
      (initPatternsJvmState [] {} jh) = some (.heapRef jh.objects.size, endSt) ∧
      (match endSt.jvmHeap.get? jh.objects.size with
       | some (.objArray _ elems) => elems.size
       | _ => 0) = 19) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GameOfLifeTestPatternEnum_values_prog
      (initPatternsJvmState [] {} jh) = some (.heapRef jh.objects.size, endSt) ∧
      (match endSt.jvmHeap.get? jh.objects.size with
       | some (.objArray _ elems) => elems.size
       | _ => 0) = 19) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GameOfLifeTestPatternEnum_valueOf_prog
      (initPatternsJvmState [(0, .str "BlinkerPattern")] {} jh) = some (eBlinker, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPatternEnum_getEntries_prog
      (initPatternsJvmState [] {} jh) = some (entries, endSt)) := by
  try dsimp only
  jvm_prove

-- =========================================================================
-- GameOfLifeTestPatternSealedEnum$WhenMappings & SealedEnum (18 methods)
-- =========================================================================

theorem gameOfLifeTestPatternSealedEnum_WhenMappings_clinit_equiv :
    let jh := initializedAllPatternsHeap
    ∃ endSt,
      Jvm.runJvmResWithHandlers patternsBaseHooks
        GameOfLifeTestPatternSealedEnum_WhenMappings_clinit_handlers (fun _ _ => none) 250
        GameOfLifeTestPatternSealedEnum_WhenMappings_clinit_prog
        (initPatternsJvmState [] {} jh) = some (.returned .unit, endSt) ∧
      (match endSt.jvmHeap.getStatic? clsGameOfLifeTestPatternWhenMappings "$EnumSwitchMapping$0" with
       | some (.heapRef a) =>
         match endSt.jvmHeap.get? a with
         | some (.intArray arr) => arr.size
         | _ => 0
       | _ => 0) = 19 := by
  try dsimp only
  jvm_prove

theorem gameOfLifeTestPatternSealedEnum_init_clinit_values_equiv :
    let jh := initializedAllPatternsHeap
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsGameOfLifeTestPatternSealedEnum [])).2
    let se := (jh.getStatic? clsGameOfLifeTestPatternSealedEnum "INSTANCE").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 GameOfLifeTestPatternSealedEnum_init_prog
      (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 30 GameOfLifeTestPatternSealedEnum_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsGameOfLifeTestPatternSealedEnum "INSTANCE" = some (.heapRef 0)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 150
      GameOfLifeTestPatternSealedEnum_values_delegate_lambda_0_prog
      (initPatternsJvmState [] {} jh) = some (.heapRef (jh.objects.size + 1), endSt) ∧
      (getListElems? endSt.jvmHeap (.heapRef (jh.objects.size + 1))).map
        (fun arr => arr.toList.filterMap (getInstanceClass? endSt.jvmHeap)) =
        some (allTestPatternMembers.map Prod.fst)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GameOfLifeTestPatternSealedEnum_getValues_prog
      (initPatternsJvmState [(0, se)] {} jh) = some (.heapRef (jh.objects.size + 1), endSt) ∧
      (getListElems? endSt.jvmHeap (.heapRef (jh.objects.size + 1))).map
        (fun arr => arr.toList.filterMap (getInstanceClass? endSt.jvmHeap)) =
        some (allTestPatternMembers.map Prod.fst)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 GameOfLifeTestPatternSealedEnum_getEnumClass_prog
      (initPatternsJvmState [(0, se)] {} jh) =
      some (.ext (.kClass clsGameOfLifeTestPatternEnum), endSt)) := by
  try dsimp only
  jvm_prove

theorem gameOfLifeTestPatternSealedEnum_ordinalOf_and_nameOf_equiv :
    let jh := initializedAllPatternsHeap
    let se := (jh.getStatic? clsGameOfLifeTestPatternSealedEnum "INSTANCE").getD .null
    let p0 := (jh.getStatic? clsGosperGliderGunPattern "INSTANCE").getD .null
    let p5 := (jh.getStatic? clsBlinkerPattern "INSTANCE").getD .null
    let p10 := (jh.getStatic? clsGliderPattern "INSTANCE").getD .null
    let p18 := (jh.getStatic? clsTubPattern "INSTANCE").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 150 GameOfLifeTestPatternSealedEnum_ordinalOf_prog
      (initPatternsJvmState [(0, se), (1, p0)] {} jh) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 150 GameOfLifeTestPatternSealedEnum_ordinalOf_prog
      (initPatternsJvmState [(0, se), (1, p5)] {} jh) = some (.i32 5, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 150 GameOfLifeTestPatternSealedEnum_ordinalOf_prog
      (initPatternsJvmState [(0, se), (1, p10)] {} jh) = some (.i32 10, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 150 GameOfLifeTestPatternSealedEnum_ordinalOf_prog
      (initPatternsJvmState [(0, se), (1, p18)] {} jh) = some (.i32 18, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 150 GameOfLifeTestPatternSealedEnum_nameOf_prog
      (initPatternsJvmState [(0, se), (1, p0)] {} jh) = some (.str "GosperGliderGunPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 150 GameOfLifeTestPatternSealedEnum_nameOf_prog
      (initPatternsJvmState [(0, se), (1, p5)] {} jh) = some (.str "BlinkerPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 150 GameOfLifeTestPatternSealedEnum_nameOf_prog
      (initPatternsJvmState [(0, se), (1, p10)] {} jh) = some (.str "GliderPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 150 GameOfLifeTestPatternSealedEnum_nameOf_prog
      (initPatternsJvmState [(0, se), (1, p18)] {} jh) = some (.str "TubPattern", endSt)) := by
  try dsimp only
  jvm_prove

theorem gameOfLifeTestPatternSealedEnum_valueOf_and_bijection_equiv :
    let jh := initializedAllPatternsHeap
    let se := (jh.getStatic? clsGameOfLifeTestPatternSealedEnum "INSTANCE").getD .null
    let p0 := (jh.getStatic? clsGosperGliderGunPattern "INSTANCE").getD .null
    let p5 := (jh.getStatic? clsBlinkerPattern "INSTANCE").getD .null
    let p18 := (jh.getStatic? clsTubPattern "INSTANCE").getD .null
    let e0 := (jh.getStatic? clsGameOfLifeTestPatternEnum "GosperGliderGunPattern").getD .null
    let e5 := (jh.getStatic? clsGameOfLifeTestPatternEnum "BlinkerPattern").getD .null
    let e18 := (jh.getStatic? clsGameOfLifeTestPatternEnum "TubPattern").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 80 GameOfLifeTestPatternSealedEnum_valueOf_prog
      (initPatternsJvmState [(0, se), (1, .str "GosperGliderGunPattern")] {} jh) = some (p0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 80 GameOfLifeTestPatternSealedEnum_valueOf_prog
      (initPatternsJvmState [(0, se), (1, .str "BlinkerPattern")] {} jh) = some (p5, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 80 GameOfLifeTestPatternSealedEnum_valueOf_prog
      (initPatternsJvmState [(0, se), (1, .str "TubPattern")] {} jh) = some (p18, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 150
      GameOfLifeTestPatternSealedEnum_sealedObjectToEnum_prog
      (initPatternsJvmState [(0, se), (1, p0)] {} jh) = some (e0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 150
      GameOfLifeTestPatternSealedEnum_sealedObjectToEnum_prog
      (initPatternsJvmState [(0, se), (1, p5)] {} jh) = some (e5, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 150
      GameOfLifeTestPatternSealedEnum_sealedObjectToEnum_prog
      (initPatternsJvmState [(0, se), (1, p18)] {} jh) = some (e18, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 80
      GameOfLifeTestPatternSealedEnum_enumToSealedObject_prog
      (initPatternsJvmState [(0, se), (1, e0)] {} jh) = some (p0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 80
      GameOfLifeTestPatternSealedEnum_enumToSealedObject_prog
      (initPatternsJvmState [(0, se), (1, e5)] {} jh) = some (p5, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 80
      GameOfLifeTestPatternSealedEnum_enumToSealedObject_prog
      (initPatternsJvmState [(0, se), (1, e18)] {} jh) = some (p18, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 GameOfLifeTestPatternSealedEnum_compare_prog
      (initPatternsJvmState [(0, se), (1, p18), (2, p0)] {} jh) = some (.i32 18, endSt)) := by
  try dsimp only
  jvm_prove

theorem gameOfLifeTestPatternSealedEnum_valueOf_unknown_throws_equiv :
    let jh := initializedAllPatternsHeap
    let se := (jh.getStatic? clsGameOfLifeTestPatternSealedEnum "INSTANCE").getD .null
    ∃ endSt,
      Jvm.runJvmResWithHandlers patternsBaseHooks [] (fun _ _ => none) 80
        GameOfLifeTestPatternSealedEnum_valueOf_prog
        (initPatternsJvmState [(0, se), (1, .str "NotAPattern")] {} jh) =
        some (.thrown (.heapRef jh.objects.size), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef jh.objects.size) "message" =
        some (.str "No sealed enum constant NotAPattern") := by
  try dsimp only
  jvm_prove

theorem gameOfLifeTestPatternSealedEnum_bridges_equiv :
    let jh := initializedAllPatternsHeap
    let se := (jh.getStatic? clsGameOfLifeTestPatternSealedEnum "INSTANCE").getD .null
    let p5 := (jh.getStatic? clsBlinkerPattern "INSTANCE").getD .null
    let p18 := (jh.getStatic? clsTubPattern "INSTANCE").getD .null
    let e5 := (jh.getStatic? clsGameOfLifeTestPatternEnum "BlinkerPattern").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 GameOfLifeTestPatternSealedEnum_ordinalOf_1_prog
      (initPatternsJvmState [(0, se), (1, p5)] {} jh) = some (.i32 5, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 GameOfLifeTestPatternSealedEnum_nameOf_1_prog
      (initPatternsJvmState [(0, se), (1, p5)] {} jh) = some (.str "BlinkerPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 GameOfLifeTestPatternSealedEnum_valueOf_1_prog
      (initPatternsJvmState [(0, se), (1, .str "BlinkerPattern")] {} jh) = some (p5, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15
      GameOfLifeTestPatternSealedEnum_sealedObjectToEnum_1_prog
      (initPatternsJvmState [(0, se), (1, p5)] {} jh) = some (e5, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15
      GameOfLifeTestPatternSealedEnum_enumToSealedObject_1_prog
      (initPatternsJvmState [(0, se), (1, e5)] {} jh) = some (p5, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 GameOfLifeTestPatternSealedEnum_compare_1_prog
      (initPatternsJvmState [(0, se), (1, p18), (2, p5)] {} jh) = some (.i32 13, endSt)) := by
  try dsimp only
  jvm_prove

-- =========================================================================
-- GameOfLifeTestPattern_SealedEnumKt (7 methods)
-- =========================================================================

theorem gameOfLifeTestPattern_SealedEnumKt_equiv :
    let jh := initializedAllPatternsHeap
    let comp := (jh.getStatic? clsGameOfLifeTestPattern "Companion").getD .null
    let se := (jh.getStatic? clsGameOfLifeTestPatternSealedEnum "INSTANCE").getD .null
    let p5 := (jh.getStatic? clsBlinkerPattern "INSTANCE").getD .null
    let e5 := (jh.getStatic? clsGameOfLifeTestPatternEnum "BlinkerPattern").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GameOfLifeTestPattern_SealedEnumKt_getEnum_prog
      (initPatternsJvmState [(0, p5)] {} jh) = some (e5, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20
      GameOfLifeTestPattern_SealedEnumKt_getSealedObject_prog
      (initPatternsJvmState [(0, e5)] {} jh) = some (p5, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GameOfLifeTestPattern_SealedEnumKt_getOrdinal_prog
      (initPatternsJvmState [(0, p5)] {} jh) = some (.i32 5, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GameOfLifeTestPattern_SealedEnumKt_getName_prog
      (initPatternsJvmState [(0, p5)] {} jh) = some (.str "BlinkerPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GameOfLifeTestPattern_SealedEnumKt_getValues_prog
      (initPatternsJvmState [(0, comp)] {} jh) = some (.heapRef (jh.objects.size + 1), endSt) ∧
      (getListElems? endSt.jvmHeap (.heapRef (jh.objects.size + 1))).map
        (fun arr => arr.toList.filterMap (getInstanceClass? endSt.jvmHeap)) =
        some (allTestPatternMembers.map Prod.fst)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20
      GameOfLifeTestPattern_SealedEnumKt_getSealedEnum_prog
      (initPatternsJvmState [(0, comp)] {} jh) = some (se, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 GameOfLifeTestPattern_SealedEnumKt_valueOf_prog
      (initPatternsJvmState [(0, comp), (1, .str "BlinkerPattern")] {} jh) = some (p5, endSt)) := by
  try dsimp only
  jvm_prove

end Patterns.KotlinJvmVerification

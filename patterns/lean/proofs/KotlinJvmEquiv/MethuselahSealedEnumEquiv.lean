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
# JVM Bytecode Equivalence for `MethuselahPattern` SealedEnum Classes (31 methods)

Covers all methods of:
- `MethuselahPatternEnum` (6 methods)
- `MethuselahPatternSealedEnum$WhenMappings` (1 method)
- `MethuselahPatternSealedEnum` (17 methods)
- `MethuselahPattern_SealedEnumKt` (7 methods)
-/

def initializedMethuselahHeap : Jvm.JvmHeap PatternsExt :=
  let h0 : Jvm.JvmHeap PatternsExt := {}
  let (aBlom, h1) := h0.allocFast (.instance clsBlomPattern [])
  let h1 := h1.setStatic clsBlomPattern "INSTANCE" (.heapRef aBlom)
  let (a52448, h2) := h1.allocFast (.instance clsPattern52448M [])
  let h2 := h2.setStatic clsPattern52448M "INSTANCE" (.heapRef a52448)
  let (aRPent, h3) := h2.allocFast (.instance clsRPentominoPattern [])
  let h3 := h3.setStatic clsRPentominoPattern "INSTANCE" (.heapRef aRPent)
  let (e0, h4) := h3.allocFast (.instance clsMethuselahPatternEnum
    [("name", .str "BlomPattern"), ("ordinal", .i32 0)])
  let (e1, h5) := h4.allocFast (.instance clsMethuselahPatternEnum
    [("name", .str "Pattern52448M"), ("ordinal", .i32 1)])
  let (e2, h6) := h5.allocFast (.instance clsMethuselahPatternEnum
    [("name", .str "RPentominoPattern"), ("ordinal", .i32 2)])
  let h6 := h6.setStatic clsMethuselahPatternEnum "BlomPattern" (.heapRef e0)
  let h6 := h6.setStatic clsMethuselahPatternEnum "Pattern52448M" (.heapRef e1)
  let h6 := h6.setStatic clsMethuselahPatternEnum "RPentominoPattern" (.heapRef e2)
  let (valsArr, h7) := h6.allocFast (.objArray clsMethuselahPatternEnum
    #[.heapRef e0, .heapRef e1, .heapRef e2])
  let h7 := h7.setStatic clsMethuselahPatternEnum "$VALUES" (.heapRef valsArr)
  let h7 := h7.setStatic clsMethuselahPatternEnum "$ENTRIES" (.ext (.enumEntries valsArr))
  let (wmArr, h8) := h7.allocFast (.intArray #[1, 2, 3])
  let h8 := h8.setStatic clsMethuselahPatternWhenMappings "$EnumSwitchMapping$0" (.heapRef wmArr)
  let (seAddr, h9) := h8.allocFast (.instance clsMethuselahPatternSealedEnum [])
  let h9 := h9.setStatic clsMethuselahPatternSealedEnum "INSTANCE" (.heapRef seAddr)
  let h9 := h9.setStatic clsMethuselahPatternSealedEnum "values$delegate"
    (.ext (.lazyDelegate "PUBLICATION" clsMethuselahPatternSealedEnum))
  let (compAddr, h10) := h9.allocFast (.instance clsMethuselahPatternCompanion [])
  h10.setStatic clsMethuselahPattern "Companion" (.heapRef compAddr)

-- =========================================================================
-- MethuselahPatternEnum (6 methods)
-- =========================================================================

theorem methuselahPatternEnum_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast (.instance clsMethuselahPatternEnum [])).2
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 15 MethuselahPatternEnum_init_prog
        (initPatternsJvmState [(0, .heapRef 0), (1, .str "BlomPattern"), (2, .i32 0)] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str "BlomPattern") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "ordinal" = some (.i32 0) := by
  try dsimp only
  jvm_prove

theorem methuselahPatternEnum_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes patternsBaseHooks 80 MethuselahPatternEnum_clinit_prog
        (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      (endSt.jvmHeap.getStatic? clsMethuselahPatternEnum "BlomPattern" >>=
        fun v => endSt.jvmHeap.readField? v "ordinal") = some (.i32 0) ∧
      (endSt.jvmHeap.getStatic? clsMethuselahPatternEnum "Pattern52448M" >>=
        fun v => endSt.jvmHeap.readField? v "ordinal") = some (.i32 1) ∧
      (endSt.jvmHeap.getStatic? clsMethuselahPatternEnum "RPentominoPattern" >>=
        fun v => endSt.jvmHeap.readField? v "ordinal") = some (.i32 2) := by
  try dsimp only
  jvm_prove

theorem methuselahPatternEnum_values_and_entries_equiv :
    let jh := initializedMethuselahHeap
    let e1 := (jh.getStatic? clsMethuselahPatternEnum "Pattern52448M").getD .null
    let entries := (jh.getStatic? clsMethuselahPatternEnum "$ENTRIES").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 MethuselahPatternEnum__values_prog
      (initPatternsJvmState [] {} jh) = some (.heapRef jh.objects.size, endSt) ∧
      (match endSt.jvmHeap.get? jh.objects.size with
       | some (.objArray _ elems) => elems.size
       | _ => 0) = 3) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 MethuselahPatternEnum_values_prog
      (initPatternsJvmState [] {} jh) = some (.heapRef jh.objects.size, endSt) ∧
      (match endSt.jvmHeap.get? jh.objects.size with
       | some (.objArray _ elems) => elems.size
       | _ => 0) = 3) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 MethuselahPatternEnum_valueOf_prog
      (initPatternsJvmState [(0, .str "Pattern52448M")] {} jh) = some (e1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 MethuselahPatternEnum_getEntries_prog
      (initPatternsJvmState [] {} jh) = some (entries, endSt)) := by
  try dsimp only
  jvm_prove

-- =========================================================================
-- MethuselahPatternSealedEnum$WhenMappings & MethuselahPatternSealedEnum (18 methods)
-- =========================================================================

theorem methuselahPatternSealedEnum_WhenMappings_clinit_equiv :
    let jh := initializedMethuselahHeap
    ∃ endSt,
      Jvm.runJvmResWithHandlers patternsBaseHooks
        MethuselahPatternSealedEnum_WhenMappings_clinit_handlers (fun _ _ => none) 80
        MethuselahPatternSealedEnum_WhenMappings_clinit_prog
        (initPatternsJvmState [] {} jh) = some (.returned .unit, endSt) ∧
      (match endSt.jvmHeap.getStatic? clsMethuselahPatternWhenMappings "$EnumSwitchMapping$0" with
       | some (.heapRef a) =>
         match endSt.jvmHeap.get? a with
         | some (.intArray arr) => arr.toList
         | _ => []
       | _ => []) = [1, 2, 3] := by
  try dsimp only
  jvm_prove

theorem methuselahPatternSealedEnum_init_clinit_values_equiv :
    let jh := initializedMethuselahHeap
    let jh0 := (({} : Jvm.JvmHeap PatternsExt).allocFast
      (.instance clsMethuselahPatternSealedEnum [])).2
    let se := (jh.getStatic? clsMethuselahPatternSealedEnum "INSTANCE").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 10 MethuselahPatternSealedEnum_init_prog
      (initPatternsJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 30 MethuselahPatternSealedEnum_clinit_prog
      (initPatternsJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsMethuselahPatternSealedEnum "INSTANCE" = some (.heapRef 0)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40
      MethuselahPatternSealedEnum_values_delegate_lambda_0_prog
      (initPatternsJvmState [] {} jh) = some (.heapRef (jh.objects.size + 1), endSt) ∧
      (getListElems? endSt.jvmHeap (.heapRef (jh.objects.size + 1))).map
        (fun arr => arr.toList.filterMap (getInstanceClass? endSt.jvmHeap)) =
        some [clsBlomPattern, clsPattern52448M, clsRPentominoPattern]) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 MethuselahPatternSealedEnum_getValues_prog
      (initPatternsJvmState [(0, se)] {} jh) = some (.heapRef (jh.objects.size + 1), endSt) ∧
      (getListElems? endSt.jvmHeap (.heapRef (jh.objects.size + 1))).map
        (fun arr => arr.toList.filterMap (getInstanceClass? endSt.jvmHeap)) =
        some [clsBlomPattern, clsPattern52448M, clsRPentominoPattern]) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 MethuselahPatternSealedEnum_getEnumClass_prog
      (initPatternsJvmState [(0, se)] {} jh) =
      some (.ext (.kClass clsMethuselahPatternEnum), endSt)) := by
  try dsimp only
  jvm_prove

theorem methuselahPatternSealedEnum_ops_equiv :
    let jh := initializedMethuselahHeap
    let se := (jh.getStatic? clsMethuselahPatternSealedEnum "INSTANCE").getD .null
    let m0 := (jh.getStatic? clsBlomPattern "INSTANCE").getD .null
    let m1 := (jh.getStatic? clsPattern52448M "INSTANCE").getD .null
    let m2 := (jh.getStatic? clsRPentominoPattern "INSTANCE").getD .null
    let e0 := (jh.getStatic? clsMethuselahPatternEnum "BlomPattern").getD .null
    let e1 := (jh.getStatic? clsMethuselahPatternEnum "Pattern52448M").getD .null
    let e2 := (jh.getStatic? clsMethuselahPatternEnum "RPentominoPattern").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 MethuselahPatternSealedEnum_ordinalOf_prog
      (initPatternsJvmState [(0, se), (1, m0)] {} jh) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 MethuselahPatternSealedEnum_ordinalOf_prog
      (initPatternsJvmState [(0, se), (1, m1)] {} jh) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 MethuselahPatternSealedEnum_ordinalOf_prog
      (initPatternsJvmState [(0, se), (1, m2)] {} jh) = some (.i32 2, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 MethuselahPatternSealedEnum_nameOf_prog
      (initPatternsJvmState [(0, se), (1, m0)] {} jh) = some (.str "BlomPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 MethuselahPatternSealedEnum_nameOf_prog
      (initPatternsJvmState [(0, se), (1, m1)] {} jh) = some (.str "Pattern52448M", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 MethuselahPatternSealedEnum_nameOf_prog
      (initPatternsJvmState [(0, se), (1, m2)] {} jh) = some (.str "RPentominoPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 50 MethuselahPatternSealedEnum_valueOf_prog
      (initPatternsJvmState [(0, se), (1, .str "BlomPattern")] {} jh) = some (m0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 50 MethuselahPatternSealedEnum_valueOf_prog
      (initPatternsJvmState [(0, se), (1, .str "Pattern52448M")] {} jh) = some (m1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 50 MethuselahPatternSealedEnum_valueOf_prog
      (initPatternsJvmState [(0, se), (1, .str "RPentominoPattern")] {} jh) = some (m2, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 MethuselahPatternSealedEnum_sealedObjectToEnum_prog
      (initPatternsJvmState [(0, se), (1, m0)] {} jh) = some (e0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 MethuselahPatternSealedEnum_sealedObjectToEnum_prog
      (initPatternsJvmState [(0, se), (1, m1)] {} jh) = some (e1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 MethuselahPatternSealedEnum_sealedObjectToEnum_prog
      (initPatternsJvmState [(0, se), (1, m2)] {} jh) = some (e2, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 MethuselahPatternSealedEnum_enumToSealedObject_prog
      (initPatternsJvmState [(0, se), (1, e0)] {} jh) = some (m0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 MethuselahPatternSealedEnum_enumToSealedObject_prog
      (initPatternsJvmState [(0, se), (1, e1)] {} jh) = some (m1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 40 MethuselahPatternSealedEnum_enumToSealedObject_prog
      (initPatternsJvmState [(0, se), (1, e2)] {} jh) = some (m2, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 MethuselahPatternSealedEnum_compare_prog
      (initPatternsJvmState [(0, se), (1, m2), (2, m0)] {} jh) = some (.i32 2, endSt)) := by
  try dsimp only
  jvm_prove

theorem methuselahPatternSealedEnum_valueOf_unknown_throws_equiv :
    let jh := initializedMethuselahHeap
    let se := (jh.getStatic? clsMethuselahPatternSealedEnum "INSTANCE").getD .null
    ∃ endSt,
      Jvm.runJvmResWithHandlers patternsBaseHooks [] (fun _ _ => none) 50
        MethuselahPatternSealedEnum_valueOf_prog
        (initPatternsJvmState [(0, se), (1, .str "Unknown")] {} jh) =
        some (.thrown (.heapRef jh.objects.size), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef jh.objects.size) "message" =
        some (.str "No sealed enum constant Unknown") := by
  try dsimp only
  jvm_prove

theorem methuselahPatternSealedEnum_bridges_equiv :
    let jh := initializedMethuselahHeap
    let se := (jh.getStatic? clsMethuselahPatternSealedEnum "INSTANCE").getD .null
    let m1 := (jh.getStatic? clsPattern52448M "INSTANCE").getD .null
    let m2 := (jh.getStatic? clsRPentominoPattern "INSTANCE").getD .null
    let e1 := (jh.getStatic? clsMethuselahPatternEnum "Pattern52448M").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 MethuselahPatternSealedEnum_ordinalOf_1_prog
      (initPatternsJvmState [(0, se), (1, m1)] {} jh) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 MethuselahPatternSealedEnum_nameOf_1_prog
      (initPatternsJvmState [(0, se), (1, m1)] {} jh) = some (.str "Pattern52448M", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 MethuselahPatternSealedEnum_valueOf_1_prog
      (initPatternsJvmState [(0, se), (1, .str "Pattern52448M")] {} jh) = some (m1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 MethuselahPatternSealedEnum_sealedObjectToEnum_1_prog
      (initPatternsJvmState [(0, se), (1, m1)] {} jh) = some (e1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 MethuselahPatternSealedEnum_enumToSealedObject_1_prog
      (initPatternsJvmState [(0, se), (1, e1)] {} jh) = some (m1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 15 MethuselahPatternSealedEnum_compare_1_prog
      (initPatternsJvmState [(0, se), (1, m2), (2, m1)] {} jh) = some (.i32 1, endSt)) := by
  try dsimp only
  jvm_prove

-- =========================================================================
-- MethuselahPattern_SealedEnumKt (7 methods)
-- =========================================================================

theorem methuselahPattern_SealedEnumKt_equiv :
    let jh := initializedMethuselahHeap
    let comp := (jh.getStatic? clsMethuselahPattern "Companion").getD .null
    let se := (jh.getStatic? clsMethuselahPatternSealedEnum "INSTANCE").getD .null
    let m2 := (jh.getStatic? clsRPentominoPattern "INSTANCE").getD .null
    let e2 := (jh.getStatic? clsMethuselahPatternEnum "RPentominoPattern").getD .null
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 MethuselahPattern_SealedEnumKt_getEnum_prog
      (initPatternsJvmState [(0, m2)] {} jh) = some (e2, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 MethuselahPattern_SealedEnumKt_getSealedObject_prog
      (initPatternsJvmState [(0, e2)] {} jh) = some (m2, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 MethuselahPattern_SealedEnumKt_getOrdinal_prog
      (initPatternsJvmState [(0, m2)] {} jh) = some (.i32 2, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 MethuselahPattern_SealedEnumKt_getName_prog
      (initPatternsJvmState [(0, m2)] {} jh) = some (.str "RPentominoPattern", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 MethuselahPattern_SealedEnumKt_getValues_prog
      (initPatternsJvmState [(0, comp)] {} jh) = some (.heapRef (jh.objects.size + 1), endSt) ∧
      (getListElems? endSt.jvmHeap (.heapRef (jh.objects.size + 1))).map
        (fun arr => arr.toList.filterMap (getInstanceClass? endSt.jvmHeap)) =
        some [clsBlomPattern, clsPattern52448M, clsRPentominoPattern]) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 MethuselahPattern_SealedEnumKt_getSealedEnum_prog
      (initPatternsJvmState [(0, comp)] {} jh) = some (se, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes patternsBaseHooks 20 MethuselahPattern_SealedEnumKt_valueOf_prog
      (initPatternsJvmState [(0, comp), (1, .str "RPentominoPattern")] {} jh) = some (m2, endSt)) := by
  try dsimp only
  jvm_prove

end Patterns.KotlinJvmVerification

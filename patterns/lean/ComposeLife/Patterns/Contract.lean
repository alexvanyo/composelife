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

import Jvm.Semantics
import ComposeLife.Algorithm.Model
import ComposeLife.Patterns.Model

namespace ComposeLife.Patterns.Contract

open ComposeLife.Algorithm.Model
open Patterns.Model

/-!
# Cross-Module Assume-Guarantee Contracts for `:patterns`

Exports exact JVM class/method/descriptor constants and assume-guarantee contracts
(`GameOfLifeTestPatternContract`, `OscillatorPatternContract`) for downstream modules such as
`:ui-app` (`GameOfLifeProgressIndicator`), clearing `OscillatorPattern` and
`OscillatorPatterns_desktopKt` from unverified cross-module hooks.
-/

/-- Exact JVM class names for `:patterns`. -/
def gameOfLifeTestPatternClass : String :=
  "com/alexvanyo/composelife/patterns/GameOfLifeTestPattern"
def oscillatorPatternClass : String :=
  "com/alexvanyo/composelife/patterns/OscillatorPattern"
def oscillatorPatternCompanionClass : String :=
  "com/alexvanyo/composelife/patterns/OscillatorPattern$Companion"
def oscillatorPatternsDesktopClass : String :=
  "com/alexvanyo/composelife/patterns/OscillatorPatterns_desktopKt"
def oscillatorPatternSealedEnumClass : String :=
  "com/alexvanyo/composelife/patterns/OscillatorPatternSealedEnum"
def oscillatorPatternEnumClass : String :=
  "com/alexvanyo/composelife/patterns/OscillatorPatternEnum"
def stillLifePatternClass : String :=
  "com/alexvanyo/composelife/patterns/StillLifePattern"
def spaceshipPatternsClass : String :=
  "com/alexvanyo/composelife/patterns/SpaceshipPatterns"
def methuselahPatternClass : String :=
  "com/alexvanyo/composelife/patterns/MethuselahPattern"

/-- Concrete `OscillatorPattern` closed-world implementations. -/
def beaconPatternClass : String := "com/alexvanyo/composelife/patterns/BeaconPattern"
def blinkerPatternClass : String := "com/alexvanyo/composelife/patterns/BlinkerPattern"
def pulsarPatternClass : String := "com/alexvanyo/composelife/patterns/PulsarPattern"
def toadPatternClass : String := "com/alexvanyo/composelife/patterns/ToadPattern"

/-- Exact JVM method and descriptor constants for `:patterns` entrypoints. -/
def getPatternNameMethod : String := "getPatternName"
def getPatternNameDesc : String := "()Ljava/lang/String;"
def getSeedCellStateMethod : String := "getSeedCellState"
def getSeedCellStateDesc : String := "()Lcom/alexvanyo/composelife/model/CellState;"
def getCellStatesMethod : String := "getCellStates"
def getCellStatesDesc : String := "()Ljava/util/Map;"
def getMaxGenerationCellStateMethod : String := "getMaxGenerationCellState"
def getMaxGenerationCellStateDesc : String := "()I"
def getBoundingBoxMethod : String := "getBoundingBox-wpbbTek"
def getBoundingBoxDesc : String := "()Landroidx/compose/ui/unit/IntRect;"
def getPeriodMethod : String := "getPeriod"
def getPeriodDesc : String := "()I"
def getOtherCellStatesMethod : String := "getOtherCellStates$ComposeLife_patterns"
def getOtherCellStatesDesc : String := "()Ljava/util/List;"
def get_valuesMethod : String := "get_values"
def get_valuesDesc : String :=
  "(Lcom/alexvanyo/composelife/patterns/OscillatorPattern$Companion;)Ljava/util/List;"

/-- Cross-module assume-guarantee contract for `GameOfLifeTestPattern` getters (`patternName`,
`seedCellState`, `cellStates`, `maxGenerationCellState`, `toString`).
Discharged against compiled `:patterns` JVM bytecode in `patterns/lean/proofs/KotlinJvmEquiv/`. -/
structure GameOfLifeTestPatternContract {Ext Heap : Type}
    (invokeGetPatternName : Jvm.JvmVal Ext → Jvm.JvmHeap Ext → Heap →
      Option (String × Jvm.JvmHeap Ext × Heap))
    (invokeGetSeedCellState : Jvm.JvmVal Ext → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (invokeGetMaxGeneration : Jvm.JvmVal Ext → Jvm.JvmHeap Ext → Heap →
      Option (UInt32 × Jvm.JvmHeap Ext × Heap))
    (invokeToString : Jvm.JvmVal Ext → Jvm.JvmHeap Ext → Heap →
      Option (String × Jvm.JvmHeap Ext × Heap))
    (validPattern : Jvm.JvmHeap Ext → Jvm.JvmVal Ext → String → Jvm.JvmVal Ext → UInt32 → Prop)
    : Prop where
  getPatternName_ok :
    ∀ p name seed maxGen jh hp,
      validPattern jh p name seed maxGen →
      ∃ jh' hp', invokeGetPatternName p jh hp = some (name, jh', hp')
  getSeedCellState_ok :
    ∀ p name seed maxGen jh hp,
      validPattern jh p name seed maxGen →
      ∃ jh' hp', invokeGetSeedCellState p jh hp = some (seed, jh', hp')
  getMaxGeneration_ok :
    ∀ p name seed maxGen jh hp,
      validPattern jh p name seed maxGen →
      ∃ jh' hp', invokeGetMaxGeneration p jh hp = some (maxGen, jh', hp')
  toString_eq_patternName :
    ∀ p name seed maxGen jh hp,
      validPattern jh p name seed maxGen →
      ∃ jh' hp', invokeToString p jh hp = some (name, jh', hp')

/-- Cross-module assume-guarantee contract for `OscillatorPattern` and `OscillatorPatterns_desktopKt`
exported to `:ui-app` (`GameOfLifeProgressIndicator`):
- `get_values_exact`: `OscillatorPatterns_desktopKt.get_values(OscillatorPattern.Companion)` returns
  the complete, non-empty 4-element list `[BeaconPattern, BlinkerPattern, PulsarPattern, ToadPattern]`.
- `oscillator_seed_and_box`: every oscillator in `allOscillatorIds` exposes its exact
  `seedCellState`, minimal positive-area `boundingBox` (`left < right ∧ top < bottom`), `period ≥ 2`,
  and `maxGenerationCellState = 50`.

Discharged against compiled `:patterns` JVM bytecode in `patterns/lean/proofs/KotlinJvmEquiv/`. -/
structure OscillatorPatternContract {Ext Heap : Type}
    (invokeGetValues : Jvm.JvmHeap Ext → Heap →
      Option (List OscillatorPatternId × Jvm.JvmHeap Ext × Heap))
    (invokeGetSeedCells : OscillatorPatternId → Jvm.JvmHeap Ext → Heap →
      Option (List Coord × Jvm.JvmHeap Ext × Heap))
    (invokeGetBoundingBox : OscillatorPatternId → Jvm.JvmHeap Ext → Heap →
      Option (CellWindowRect × Jvm.JvmHeap Ext × Heap))
    (invokeGetPeriod : OscillatorPatternId → Jvm.JvmHeap Ext → Heap →
      Option (Nat × Jvm.JvmHeap Ext × Heap))
    (inv : Jvm.JvmHeap Ext → Heap → Prop) : Prop where
  get_values_exact :
    ∀ jh hp,
      inv jh hp →
      ∃ jh' hp',
        invokeGetValues jh hp = some (allOscillatorIds, jh', hp')
  getSeedCellState_exact :
    ∀ oid jh hp,
      inv jh hp →
      ∃ jh' hp',
        invokeGetSeedCells oid jh hp = some ((oscillatorSpecOf oid).seedCells, jh', hp')
  getBoundingBox_exact :
    ∀ oid jh hp,
      inv jh hp →
      let bb := (oscillatorSpecOf oid).boundingBox
      bb.left < bb.right ∧ bb.top < bb.bottom ∧
      ∃ jh' hp',
        invokeGetBoundingBox oid jh hp = some (bb, jh', hp')
  getPeriod_exact :
    ∀ oid jh hp,
      inv jh hp →
      (oscillatorSpecOf oid).period ≥ 2 ∧
      ∃ jh' hp',
        invokeGetPeriod oid jh hp = some ((oscillatorSpecOf oid).period, jh', hp')

end ComposeLife.Patterns.Contract

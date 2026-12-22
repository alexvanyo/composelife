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

namespace ComposeLife.Algorithm.Contract

open ComposeLife.Algorithm.Model

/-!
# Cross-Module Assume-Guarantee Contracts for `:algorithm`

Defines the reusable JVM bytecode contracts exported from `:algorithm` so upper modules
(`:ui-cells`, `:ui-app`) can assume verified `:algorithm` semantics without duplicating Conway's
Game of Life models or stubbing cross-module calls. All contracts are discharged against the
compiled `:algorithm` JVM bytecode in `algorithm/lean/proofs/KotlinJvmEquiv/AlgorithmContracts.lean`.
-/

/-- Exact JVM class, method, and descriptor constants for `:algorithm` entrypoints. -/
def gameOfLifeAlgorithmClass : String := "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
def computeGenerationWithStepMethod : String := "computeGenerationWithStep"
def computeGenerationWithStepDesc : String :=
  "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;"

def gameOfLifeStepClass : String := "com/alexvanyo/composelife/algorithm/GameOfLifeStepKt"
def stepGenerationMethod : String := "stepGeneration"
def stepGenerationDesc : String := "(Ljava/util/Set;)Ljava/util/Set;"
def stepGenerationsMethod : String := "stepGenerations"
def stepGenerationsDesc : String := "(Ljava/util/Set;I)Ljava/util/Set;"

def cellStateClass : String := "com/alexvanyo/composelife/model/CellState"
def withCellMethod : String := "withCell-ar5cAso"
def withCellDesc : String := "(JZ)Lcom/alexvanyo/composelife/model/CellState;"
def unionMethod : String := "union"
def unionDesc : String := "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/CellState;"
def subtractMethod : String := "subtract"
def subtractDesc : String := "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/CellState;"
def getBoundingBoxMethod : String := "getBoundingBox-wpbbTek"
def getBoundingBoxDesc : String := "()Landroidx/compose/ui/unit/IntRect;"

def rleSerializerClass : String := "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer"
def serializeToStringMethod : String := "serializeToString"
def serializeToStringDesc : String := "(Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/sequences/Sequence;"
def deserializeToCellStateMethod : String := "deserializeToCellState"
def deserializeToCellStateDesc : String :=
  "(Lkotlin/sequences/Sequence;)Lcom/alexvanyo/composelife/model/DeserializationResult;"

/-- Cross-module assume-guarantee contract for stepping a `CellState` by `generationsPerStep`
generations: for any valid cell-state value in `domain`, invoking the stepper yields a new
cell-state value whose live grid equals `conwayIterate generationsPerStep (gridOfCells cells)`. -/
def StepCellStateContract {Ext Heap : Type}
    (inv : Jvm.JvmHeap Ext → Heap → Prop)
    (extractCells : Jvm.JvmHeap Ext → Jvm.JvmVal Ext → Option (List Coord))
    (invoke : Jvm.JvmVal Ext → Nat → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (domain : List Coord → Nat → Prop) : Prop :=
  ∀ (csVal : Jvm.JvmVal Ext) (cells : List Coord) (generationsPerStep : Nat)
    (jh : Jvm.JvmHeap Ext) (hp : Heap),
    inv jh hp →
    extractCells jh csVal = some cells →
    domain cells generationsPerStep →
    ∃ ret jh' hp' cells',
      invoke csVal generationsPerStep jh hp = some (ret, jh', hp') ∧
      extractCells jh' ret = some cells' ∧
      gridOfCells cells' = conwayIterate generationsPerStep (gridOfCells cells)

/-- Cross-module assume-guarantee contract for core `CellState` operations:
`withCell`, `union`, `subtract`, and `boundingBox`. -/
structure CellStateOpsContract {Ext Heap : Type}
    (inv : Jvm.JvmHeap Ext → Heap → Prop)
    (extractCells : Jvm.JvmHeap Ext → Jvm.JvmVal Ext → Option (List Coord))
    (extractRect : Jvm.JvmHeap Ext → Jvm.JvmVal Ext → Option (Int × Int × Int × Int))
    (invokeWithCell : Jvm.JvmVal Ext → UInt64 → Bool → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (invokeUnion : Jvm.JvmVal Ext → Jvm.JvmVal Ext → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (invokeSubtract : Jvm.JvmVal Ext → Jvm.JvmVal Ext → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (invokeBoundingBox : Jvm.JvmVal Ext → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (bbDomain : List Coord → Prop) : Prop where
  withCell_ok :
    ∀ (csVal : Jvm.JvmVal Ext) (cells : List Coord) (p : UInt64) (isAlive : Bool)
      (jh : Jvm.JvmHeap Ext) (hp : Heap),
      inv jh hp →
      extractCells jh csVal = some cells →
      ∃ ret jh' hp' cells',
        invokeWithCell csVal p isAlive jh hp = some (ret, jh', hp') ∧
        extractCells jh' ret = some cells' ∧
        gridOfCells cells' = gridOfCells (withCell cells (unpackCoord p) isAlive)
  union_ok :
    ∀ (csA csB : Jvm.JvmVal Ext) (a b : List Coord)
      (jh : Jvm.JvmHeap Ext) (hp : Heap),
      inv jh hp →
      extractCells jh csA = some a →
      extractCells jh csB = some b →
      ∃ ret jh' hp' cells',
        invokeUnion csA csB jh hp = some (ret, jh', hp') ∧
        extractCells jh' ret = some cells' ∧
        gridOfCells cells' = gridOfCells (unionCells a b)
  subtract_ok :
    ∀ (csA csB : Jvm.JvmVal Ext) (a b : List Coord)
      (jh : Jvm.JvmHeap Ext) (hp : Heap),
      inv jh hp →
      extractCells jh csA = some a →
      extractCells jh csB = some b →
      ∃ ret jh' hp' cells',
        invokeSubtract csA csB jh hp = some (ret, jh', hp') ∧
        extractCells jh' ret = some cells' ∧
        gridOfCells cells' = gridOfCells (subtractCells a b)
  boundingBox_ok :
    ∀ (csVal : Jvm.JvmVal Ext) (cells : List Coord)
      (jh : Jvm.JvmHeap Ext) (hp : Heap),
      inv jh hp →
      extractCells jh csVal = some cells →
      bbDomain cells →
      ∃ ret jh' hp',
        invokeBoundingBox csVal jh hp = some (ret, jh', hp') ∧
        extractRect jh' ret = some (boundingBoxCells cells)

/-- Cross-module assume-guarantee contract for Run-Length Encoded (RLE) serialization round-trip:
serializing any finite `CellState` in `domain` to RLE lines and deserializing those lines back
succeeds and preserves the exact live-cell set up to origin normalization (`cellSetEquivModOffset`). -/
def RleRoundTripContract {Ext Heap : Type}
    (inv : Jvm.JvmHeap Ext → Heap → Prop)
    (extractCells : Jvm.JvmHeap Ext → Jvm.JvmVal Ext → Option (List Coord))
    (extractLines : Jvm.JvmHeap Ext → Jvm.JvmVal Ext → Option (List String))
    (extractDeserCells : Jvm.JvmHeap Ext → Jvm.JvmVal Ext → Option (List Coord))
    (invokeSerialize : Jvm.JvmVal Ext → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (invokeDeserialize : List String → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (domain : List Coord → Prop) : Prop :=
  ∀ (csVal : Jvm.JvmVal Ext) (cells : List Coord)
    (jh : Jvm.JvmHeap Ext) (hp : Heap),
    inv jh hp →
    extractCells jh csVal = some cells →
    domain cells →
    ∃ seqVal jh1 hp1 lines deserVal jh2 hp2 cells',
      invokeSerialize csVal jh hp = some (seqVal, jh1, hp1) ∧
      extractLines jh1 seqVal = some lines ∧
      invokeDeserialize lines jh1 hp1 = some (deserVal, jh2, hp2) ∧
      extractDeserCells jh2 deserVal = some cells' ∧
      cellSetEquivModOffset cells' cells

end ComposeLife.Algorithm.Contract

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

namespace Algorithm.KotlinModel

/-- Conway's Game of Life B3/S23 survival/birth rule used by `NaiveGameOfLifeAlgorithm`. -/
def naiveNextCellAlive (isAlive : Bool) (neighborCount : Nat) : Bool :=
  neighborCount == 3 || (neighborCount == 2 && isAlive)

/-- Iterated `n`-step evolution matching `NaiveGameOfLifeAlgorithm.computeGenerationWithStepImpl`. -/
def naiveStepN {S : Type} (step : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => naiveStepN step n (step s)

/-- Deduplicate a list preserving first-occurrence order (models `toSet` / `union`). -/
def dedupU64 (xs : List UInt64) : List UInt64 :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Pure functional model of `NaiveGameOfLifeAlgorithm.computeNextGeneration`. -/
def naiveNextGenerationModel (moore : UInt64 → List UInt64) (alive : List UInt64) : List UInt64 :=
  let neighbors := dedupU64 (alive.flatMap moore)
  let candidates := dedupU64 (neighbors ++ alive)
  let kept := candidates.filter fun cell =>
    let count := (alive.filter (fun c => (moore cell).contains c)).length
    naiveNextCellAlive (alive.contains cell) count
  dedupU64 kept

/-- Pure model of `MutableGameOfLifeState.setCellState`. -/
def setCellStateModel {S : Type} (withCell : S → UInt64 → Bool → S)
    (state : S) (coord : UInt64) (isAlive : Bool) : S :=
  withCell state coord isAlive

end Algorithm.KotlinModel

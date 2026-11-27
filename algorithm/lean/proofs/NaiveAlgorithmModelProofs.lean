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

import models.NaiveAlgorithmModel

namespace Algorithm.KotlinModel

theorem naiveNextCellAlive_birth_Impl (isAlive : Bool) :
    naiveNextCellAlive isAlive 3 = true := by
  simp [naiveNextCellAlive]

theorem naiveNextCellAlive_survive_Impl :
    naiveNextCellAlive true 2 = true := by
  simp [naiveNextCellAlive]

theorem naiveNextCellAlive_dead_two_Impl :
    naiveNextCellAlive false 2 = false := by
  simp [naiveNextCellAlive]

theorem naiveNextCellAlive_other_Impl (isAlive : Bool) (n : Nat) (h2 : n ≠ 2) (h3 : n ≠ 3) :
    naiveNextCellAlive isAlive n = false := by
  simp [naiveNextCellAlive, h2, h3]

theorem naiveStepN_zero_Impl {S : Type} (step : S → S) (s : S) :
    naiveStepN step 0 s = s := rfl

theorem naiveStepN_add_Impl {S : Type} (step : S → S) (m n : Nat) (s : S) :
    naiveStepN step (m + n) s = naiveStepN step n (naiveStepN step m s) := by
  induction m generalizing s with
  | zero => simp [naiveStepN]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (step s)

end Algorithm.KotlinModel

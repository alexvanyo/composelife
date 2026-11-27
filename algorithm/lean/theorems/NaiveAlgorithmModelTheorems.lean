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
import proofs.NaiveAlgorithmModelProofs

namespace Algorithm.KotlinModel

theorem naiveNextCellAlive_birth (isAlive : Bool) :
    naiveNextCellAlive isAlive 3 = true :=
  naiveNextCellAlive_birth_Impl isAlive

theorem naiveNextCellAlive_survive :
    naiveNextCellAlive true 2 = true :=
  naiveNextCellAlive_survive_Impl

theorem naiveNextCellAlive_dead_two :
    naiveNextCellAlive false 2 = false :=
  naiveNextCellAlive_dead_two_Impl

theorem naiveNextCellAlive_other (isAlive : Bool) (n : Nat) (h2 : n ≠ 2) (h3 : n ≠ 3) :
    naiveNextCellAlive isAlive n = false :=
  naiveNextCellAlive_other_Impl isAlive n h2 h3

theorem naiveStepN_zero {S : Type} (step : S → S) (s : S) :
    naiveStepN step 0 s = s :=
  naiveStepN_zero_Impl step s

theorem naiveStepN_add {S : Type} (step : S → S) (m n : Nat) (s : S) :
    naiveStepN step (m + n) s = naiveStepN step n (naiveStepN step m s) :=
  naiveStepN_add_Impl step m n s

end Algorithm.KotlinModel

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

import models.SceneStrategyModel
import proofs.SceneStrategyModelProofs

namespace Navigation.SceneTheorems

open Navigation.SceneModel

theorem thenStrategy_assoc {E S : Type} (a b c : List E → Option S) (entries : List E) :
    thenStrategy (thenStrategy a b) c entries = thenStrategy a (thenStrategy b c) entries :=
  thenStrategy_assoc_Impl a b c entries

theorem thenStrategy_shortCircuit {E S : Type} (a b : List E → Option S) (entries : List E) (s : S)
    (h : a entries = some s) :
    thenStrategy a b entries = some s :=
  thenStrategy_shortCircuit_Impl a b entries s h

theorem singlePaneCalculate_partition {K E : Type} (contentKey : E → K) (entries : List E)
    (scene : SinglePaneSceneModel K E) (h : singlePaneCalculate contentKey entries = some scene) :
    scene.previousEntries ++ scene.entries = entries :=
  singlePaneCalculate_partition_Impl contentKey entries scene h

theorem calculateWithFallback_primary {E S : Type} (s : List E → Option S)
    (fallback : List E → S) (entries : List E) (scene : S) (h : s entries = some scene) :
    calculateWithFallback s fallback entries = scene :=
  calculateWithFallback_primary_Impl s fallback entries scene h

theorem calculateWithFallback_none {E S : Type} (s : List E → Option S)
    (fallback : List E → S) (entries : List E) (h : s entries = none) :
    calculateWithFallback s fallback entries = fallback entries :=
  calculateWithFallback_none_Impl s fallback entries h

end Navigation.SceneTheorems

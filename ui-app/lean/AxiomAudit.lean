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

import Jvm.Audit
import theorems.InfoItemUiModelTheorems
import theorems.ActionCardNavigationBarUiModelTheorems
import theorems.AppNavigationModelTheorems
import theorems.InteractiveUniverseModelTheorems
import theorems.AppSettingsE2EModelTheorems
import theorems.AppSimulationE2EModelTheorems
import theorems.ComposeLifeAppMasterTheorems
import ComposeLife.UiApp.Contract
import proofs.Mutations

open Lean Elab Command in
elab "#audit_master_theorem_axioms" : command =>
  Jvm.checkMasterTheoremAxioms
    (fun m =>
      m == `theorems.InfoItemUiModelTheorems ||
      m == `theorems.ActionCardNavigationBarUiModelTheorems ||
      m == `theorems.AppNavigationModelTheorems ||
      m == `theorems.InteractiveUniverseModelTheorems ||
      m == `theorems.AppSettingsE2EModelTheorems ||
      m == `theorems.AppSimulationE2EModelTheorems ||
      m == `theorems.ComposeLifeAppMasterTheorems)

#audit_master_theorem_axioms

open Lean Elab Command in
elab "#audit_master_theorem_names" : command =>
  Jvm.checkMasterTheoremNames
    (fun m =>
      m == `theorems.InfoItemUiModelTheorems ||
      m == `theorems.ActionCardNavigationBarUiModelTheorems ||
      m == `theorems.AppNavigationModelTheorems ||
      m == `theorems.InteractiveUniverseModelTheorems ||
      m == `theorems.AppSettingsE2EModelTheorems ||
      m == `theorems.AppSimulationE2EModelTheorems ||
      m == `theorems.ComposeLifeAppMasterTheorems)
    (fun mod => mod.getRoot == `proofs)

#audit_master_theorem_names

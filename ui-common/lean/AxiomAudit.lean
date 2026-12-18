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
import theorems.TargetStateModelTheorems
import theorems.EasingPiecewiseModelTheorems
import theorems.ColorComponentModelTheorems
import theorems.UiUtilModelTheorems
import theorems.LayoutAndAnchorsModelTheorems
import theorems.AnimatedVisibilityUiModelTheorems
import theorems.GestureAndUtilModelTheorems
import theorems.RuntimeUtilsModelTheorems
import proofs.Mutations

open Lean Elab Command in
elab "#audit_master_theorem_axioms" : command =>
  Jvm.checkMasterTheoremAxioms
    (fun mod => mod == `theorems.TargetStateModelTheorems || mod == `theorems.EasingPiecewiseModelTheorems ||
      mod == `theorems.ColorComponentModelTheorems || mod == `theorems.UiUtilModelTheorems ||
      mod == `theorems.LayoutAndAnchorsModelTheorems || mod == `theorems.AnimatedVisibilityUiModelTheorems ||
      mod == `theorems.GestureAndUtilModelTheorems || mod == `theorems.RuntimeUtilsModelTheorems)

#audit_master_theorem_axioms

open Lean Elab Command in
elab "#audit_master_theorem_names" : command =>
  Jvm.checkMasterTheoremNames
    (fun mod => mod == `theorems.TargetStateModelTheorems || mod == `theorems.EasingPiecewiseModelTheorems ||
      mod == `theorems.ColorComponentModelTheorems || mod == `theorems.UiUtilModelTheorems ||
      mod == `theorems.LayoutAndAnchorsModelTheorems || mod == `theorems.AnimatedVisibilityUiModelTheorems ||
      mod == `theorems.GestureAndUtilModelTheorems || mod == `theorems.RuntimeUtilsModelTheorems)
    (fun mod => mod.getRoot == `proofs)

#audit_master_theorem_names

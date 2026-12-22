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
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.ViewportMath
import proofs.KotlinJvmEquiv.SelectionAndDrop
import proofs.KotlinJvmEquiv.InteractableCellUi
import proofs.KotlinJvmEquiv.CellsOverlaysAndRendererUi
import proofs.KotlinJvmEquiv.SelectionHandleUi
import proofs.KotlinJvmEquiv.CellsEnumsAndCoil
import proofs.KotlinJvmEquiv.SelectionStateData
import proofs.KotlinJvmEquiv.SelectionStateHolderAndHandles

set_option maxRecDepth 2048 in
#audit_jvm_equiv_axioms UiCells.KotlinJvmVerification UiCells.KotlinJvmBytecode

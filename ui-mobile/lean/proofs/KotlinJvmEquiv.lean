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
import proofs.KotlinJvmEquiv.LabeledSwitchUi
import proofs.KotlinJvmEquiv.LabeledSwitchLifecycleUi
import proofs.KotlinJvmEquiv.SliderAndThemeUi
import proofs.KotlinJvmEquiv.ContinuousDraggableAnchors
import proofs.KotlinJvmEquiv.LabeledSliderHelpers
import proofs.KotlinJvmEquiv.LabeledSliderUi
import proofs.KotlinJvmEquiv.LabeledSliderFloatUi
import proofs.KotlinJvmEquiv.DialogSceneStrategy
import proofs.KotlinJvmEquiv.ListDetailSceneStrategy
import proofs.KotlinJvmEquiv.TextFieldDropdownHelpers
import proofs.KotlinJvmEquiv.TextFieldDropdownUi
import proofs.KotlinJvmEquiv.EditableSliderState
import proofs.KotlinJvmEquiv.EditableSliderHelpers
import proofs.KotlinJvmEquiv.EditableSliderUi

#audit_jvm_equiv_axioms UiMobile.KotlinJvmVerification UiMobile.KotlinJvmBytecode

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
import ComposeLife.UiMobile.Contract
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
import proofs.KotlinJvmEquiv.ComposeLifeTheme
import proofs.KotlinJvmEquiv.EditableSliderLambdas
import proofs.KotlinJvmEquiv.ListDetailMeasurePolicy
import proofs.KotlinJvmEquiv.ListDetailLayoutBounds
import proofs.KotlinJvmEquiv.ThemeContrastDisplay
import proofs.KotlinJvmEquiv.ThemeContrastAndRolesEquiv
import proofs.KotlinJvmEquiv.ListDetailPaneScaffoldFull
import proofs.KotlinJvmEquiv.SpatialControllerEquiv

namespace UiMobile.KotlinJvmVerification

open UiMobile.KotlinJvmBytecode
open UiMobile.SceneStrategiesModel
open UiMobile.SceneStrategiesJvmSemantics
open ComposeJvm

/-- Bundled cross-module contract discharge for `:ui-mobile` scene strategies covering
    `DialogSceneStrategy.calculateScene` and `ListDetailSceneStrategy.calculateScene`. -/
theorem sceneStrategies_satisfies_contract :
    ComposeLife.UiMobile.Contract.SceneStrategiesCalleeContract
      (fun (v : SceneVal) => match v with | .ext (.user (.scene s)) => some s | _ => none)
      readDialogScene?
      readListDetailPaneScene?
      (fun wrappedResult entries onBack =>
        let (stratAddr, jh0) := allocDialogSceneStrategy {} wrappedResult
        let fuel := (wrappedResult.map (fun s => s.entries.length)).getD 0 * 40 + 80
        let st0 := initComposeState
          [(0, .heapRef stratAddr), (1, .ext (.user (.strategyScope onBack))),
           (2, .ext (.user (.entryList entries)))]
          default jh0
        (Jvm.runJvmRes dialogSceneCopyHooks fuel DialogSceneStrategy_calculateScene_prog st0).map
          fun (ret, endSt) => (ret, endSt.jvmHeap))
      (fun entries onBack =>
        let (stratAddr, jh0) := allocListDetailSceneStrategy {}
        let st0 := initComposeState
          [(0, .heapRef stratAddr), (1, .ext (.user (.strategyScope onBack))),
           (2, .ext (.user (.entryList entries)))]
          default jh0
        (Jvm.runJvmRes listDetailCopyHooks 150 ListDetailSceneStrategy_calculateScene_prog st0).map
          fun (ret, endSt) => (ret, endSt.jvmHeap)) :=
  { dialog := dialogSceneStrategy_satisfies_contract
    listDetail := listDetailSceneStrategy_satisfies_contract }

end UiMobile.KotlinJvmVerification

#audit_jvm_equiv_axioms UiMobile.KotlinJvmVerification UiMobile.KotlinJvmBytecode

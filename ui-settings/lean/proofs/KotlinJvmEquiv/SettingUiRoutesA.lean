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

import proofs.KotlinJvmEquiv.SettingUiBase

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

local macro "def_setting_route" nm:ident k:term : command => `(
  private theorem $(Lean.mkIdent (nm.getId.appendAfter "_ff")) :
      ∃ endSt,
        Jvm.runJvmRes settingUiHooks 900 SettingUiKt_SettingUi_lambda_0_prog
          (initComposeState (settingUiContentSlots $k .null) { user := { isFavInSet := false } }) =
          some (.ext .unitObj, endSt) ∧
        endSt.heap.rootNodes = settingUiRouteExpected $k false false :=
    runComposeUiClean_ui (sk := false) (hasUpd := false) rfl rfl
  private theorem $(Lean.mkIdent (nm.getId.appendAfter "_ft")) :
      ∃ endSt,
        Jvm.runJvmRes settingUiHooks 900 SettingUiKt_SettingUi_lambda_0_prog
          (initComposeState (settingUiContentSlots $k (.ext (.user (.onOpenFn 0))))
            { user := { isFavInSet := false } }) =
          some (.ext .unitObj, endSt) ∧
        endSt.heap.rootNodes = settingUiRouteExpected $k false true :=
    runComposeUiClean_ui (sk := false) (hasUpd := false) rfl rfl
  private theorem $(Lean.mkIdent (nm.getId.appendAfter "_tf")) :
      ∃ endSt,
        Jvm.runJvmRes settingUiHooks 900 SettingUiKt_SettingUi_lambda_0_prog
          (initComposeState (settingUiContentSlots $k .null) { user := { isFavInSet := true } }) =
          some (.ext .unitObj, endSt) ∧
        endSt.heap.rootNodes = settingUiRouteExpected $k true false :=
    runComposeUiClean_ui (sk := false) (hasUpd := false) rfl rfl
  private theorem $(Lean.mkIdent (nm.getId.appendAfter "_tt")) :
      ∃ endSt,
        Jvm.runJvmRes settingUiHooks 900 SettingUiKt_SettingUi_lambda_0_prog
          (initComposeState (settingUiContentSlots $k (.ext (.user (.onOpenFn 0))))
            { user := { isFavInSet := true } }) =
          some (.ext .unitObj, endSt) ∧
        endSt.heap.rootNodes = settingUiRouteExpected $k true true :=
    runComposeUiClean_ui (sk := false) (hasUpd := false) rfl rfl
  theorem $nm (isFav hasOpen : Bool) :
      ∃ endSt,
        Jvm.runJvmRes settingUiHooks 900 SettingUiKt_SettingUi_lambda_0_prog
          (initComposeState
            (settingUiContentSlots $k (if hasOpen then .ext (.user (.onOpenFn 0)) else .null))
            { user := { isFavInSet := isFav } }) =
          some (.ext .unitObj, endSt) ∧
        endSt.heap.rootNodes = settingUiRouteExpected $k isFav hasOpen := by
    cases isFav <;> cases hasOpen
    · exact $(Lean.mkIdent (nm.getId.appendAfter "_ff"))
    · exact $(Lean.mkIdent (nm.getId.appendAfter "_ft"))
    · exact $(Lean.mkIdent (nm.getId.appendAfter "_tf"))
    · exact $(Lean.mkIdent (nm.getId.appendAfter "_tt"))
)

def_setting_route settingUi_route_alg .algorithmImplementation
def_setting_route settingUi_route_preview .cellStatePreview
def_setting_route settingUi_route_dark .darkThemeConfig
def_setting_route settingUi_route_shape .cellShapeConfig
def_setting_route settingUi_route_syncMetered .synchronizePatternCollectionsOnMeteredNetwork
def_setting_route settingUi_route_syncPeriod .patternCollectionsSynchronizationPeriod
def_setting_route settingUi_route_sources .patternCollectionSources

end UiSettings.KotlinJvmVerification

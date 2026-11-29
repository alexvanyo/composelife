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
import proofs.KotlinJvmEquiv.SettingUiRoutesA
import proofs.KotlinJvmEquiv.SettingUiRoutesB

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-- UI Theorem 2: `SettingUi`'s `Surface` content (`lambda$0`) emits a `Column` that:
    - includes `QuickAccessSettingHeader(isFavorite, hasOnOpenInSettings)` iff `setting.quickAccessSetting != null`, and
    - routes all 14 `Setting` variants to the exact corresponding `*Ui` composable. -/
theorem settingUi_content_router_equiv
    (k : SettingKind) (isFav : Bool) (hasOpen : Bool) :
    ∃ endSt,
      Jvm.runJvmRes settingUiHooks 900 SettingUiKt_SettingUi_lambda_0_prog
        (initComposeState
          (settingUiContentSlots k (if hasOpen then .ext (.user (.onOpenFn 0)) else .null))
          { user := { isFavInSet := isFav } }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = settingUiRouteExpected k isFav hasOpen := by
  cases k with
  | algorithmImplementation => exact settingUi_route_alg isFav hasOpen
  | cellStatePreview => exact settingUi_route_preview isFav hasOpen
  | darkThemeConfig => exact settingUi_route_dark isFav hasOpen
  | cellShapeConfig => exact settingUi_route_shape isFav hasOpen
  | synchronizePatternCollectionsOnMeteredNetwork => exact settingUi_route_syncMetered isFav hasOpen
  | patternCollectionsSynchronizationPeriod => exact settingUi_route_syncPeriod isFav hasOpen
  | patternCollectionSources => exact settingUi_route_sources isFav hasOpen
  | disableAGSL => exact settingUi_route_agsl isFav hasOpen
  | disableOpenGL => exact settingUi_route_opengl isFav hasOpen
  | doNotKeepProcess => exact settingUi_route_donotkeep isFav hasOpen
  | enableClipboardWatching => exact settingUi_route_clip isFav hasOpen
  | clipboardWatchingOnboardingCompleted => exact settingUi_route_clipOnboard isFav hasOpen
  | enableWindowShapeClipping => exact settingUi_route_winClip isFav hasOpen
  | cellStatePruningPeriod => exact settingUi_route_prune isFav hasOpen

/-- Theorem 3: `QuickAccessSetting.setting` (`getSetting`) maps all 12 `QuickAccessSetting`
    variants to their exact corresponding `Setting`. -/
theorem quickAccessSetting_getSetting_equiv (q : QuickAccessKind) :
    Jvm.runJvm settingUiHooks 120 SettingUiKt_getSetting_prog
      (initComposeState [(0, .ext (.user (.quickAccessObj q)))]) =
      some (.ext (.user (.settingObj q.toSetting))) := by
  cases q <;> rfl

/-- Theorem 4: `QuickAccessSettingHeader` callbacks (`setIsFavorite` launches coroutine with
    `(isFav, q)`, `onOpenInSettingsClicked` invokes `it(setting)`) and recompose lambda. -/
theorem settingUi_callbacks_and_recompose_equiv (q : QuickAccessKind) (k : SettingKind) (isFav : Bool) :
    (∃ endSt,
      Jvm.runJvmRes settingUiHooks 40 SettingUiKt_SettingUi_lambda_0_0_0_0_prog
        (initComposeState
          [(0, .ext (.user .coroutineScope)), (1, .ext (.user .prefs)),
           (2, .ext (.user (.quickAccessObj q))), (3, .i32 (if isFav then 1 else 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedFavorite = some (isFav, q)) ∧
    (∃ endSt,
      Jvm.runJvmRes settingUiHooks 20 SettingUiKt_SettingUi_lambda_0_0_1_0_0_prog
        (initComposeState [(0, .ext (.user (.onOpenFn 0))), (1, .ext (.user (.settingObj k)))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.openedSetting = some k) ∧
    (∃ endSt,
      Jvm.runJvmRes settingUiHooks 50 SettingUiKt_SettingUi_lambda_1_prog
        (initComposeState
          [ (0, .ext (.user .prefsHolder)), (1, .ext (.user .prefs)),
            (2, .ext (.user (.ctxObj "alg"))), (3, .ext (.user (.ctxObj "preview"))),
            (4, .ext (.user (.ctxObj "dark"))), (5, .ext (.user (.ctxObj "shape"))),
            (6, .ext (.user (.ctxObj "syncMetered"))), (7, .ext (.user (.ctxObj "syncPeriod"))),
            (8, .ext (.user (.ctxObj "sources"))), (9, .ext (.user (.ctxObj "agsl"))),
            (10, .ext (.user (.ctxObj "opengl"))), (11, .ext (.user (.ctxObj "donotkeep"))),
            (12, .ext (.user (.ctxObj "clip"))), (13, .ext (.user (.ctxObj "clipOnboard"))),
            (14, .ext (.user (.ctxObj "winClip"))), (15, .ext (.user (.ctxObj "prune"))),
            (16, .ext (.user (.settingObj k))), (17, .ext (.modifier [])), (18, .null),
            (19, .i32 0), (20, .i32 0), (21, .i32 0), (22, .ext .composer), (23, .i32 0) ]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) := by
  cases isFav <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

end UiSettings.KotlinJvmVerification

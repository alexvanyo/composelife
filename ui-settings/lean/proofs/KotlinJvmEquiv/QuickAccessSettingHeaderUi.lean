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

import proofs.KotlinJvmEquiv.QuickAccessSettingHeaderUiTT

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open UiSettings.QuickAccessSettingHeaderUiModel
open ComposeJvm

/-- UI Theorem 1: End-to-end `QuickAccessSettingHeader` bytecode composes all lifted child and singleton lambdas
    (threading JVM and Compose heaps) and emits the exact `quickAccessHeaderUi` tree for every
    `(isFavorite, hasOpenInSettings)` combination. -/
theorem quickAccessSettingHeader_ui_tree_equiv (isFavorite hasOpen : Bool) :
    let openArg : QahVal := if hasOpen then .ext (.lambda "onOpenInSettings" 0) else .null
    let openOpt : Option String := if hasOpen then some "onOpenInSettings" else none
    ∃ endSt,
      Jvm.runJvmRes (qahHooks qahExecMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (initComposeState
          [(0, .i32 (if isFavorite then 1 else 0)),
           (1, .ext (.lambda "setIsFavorite" 0)),
           (2, .ext (.modifier [])),
           (3, openArg),
           (4, .ext .composer),
           (5, .i32 0),
           (6, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = quickAccessHeaderUi isFavorite "setIsFavorite" openOpt := by
  cases isFavorite <;> cases hasOpen
  · exact qah_ui_tree_ff
  · exact qah_ui_tree_ft
  · exact qah_ui_tree_tf
  · exact qah_ui_tree_tt

/-- UI Theorem 2: Universal accessibility, conditional Open-in-Settings button, and favorite icon bijection
    proved directly on the UI tree emitted by compiled `QuickAccessSettingHeader` bytecode. -/
theorem quickAccessSettingHeader_ui_properties (isFavorite hasOpen : Bool) :
    let openArg : QahVal := if hasOpen then .ext (.lambda "onOpenInSettings" 0) else .null
    ∃ endSt,
      Jvm.runJvmRes (qahHooks qahExecMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (initComposeState
          [(0, .i32 (if isFavorite then 1 else 0)),
           (1, .ext (.lambda "setIsFavorite" 0)),
           (2, .ext (.modifier [])),
           (3, openArg),
           (4, .ext .composer),
           (5, .i32 0),
           (6, .i32 0)]) =
        some (.unit, endSt) ∧
      UiNode.allInteractiveNodesAccessible endSt.heap.rootNodes = true ∧
      UiNode.hasIconWithDesc "Icons.Filled.OpenInFull" "OpenInSettings" endSt.heap.rootNodes = hasOpen ∧
      UiNode.hasIconWithDesc "Icons.Filled.Bookmark" "RemoveSettingFromQuickAccess" endSt.heap.rootNodes = isFavorite ∧
      UiNode.hasIconWithDesc "Icons.Outlined.BookmarkBorder" "AddSettingToQuickAccess" endSt.heap.rootNodes = !isFavorite := by
  have ⟨endSt, hrun, htree⟩ := quickAccessSettingHeader_ui_tree_equiv isFavorite hasOpen
  refine ⟨endSt, hrun, ?_, ?_, ?_, ?_⟩
  · rw [htree]; exact quickAccessHeader_accessible isFavorite "setIsFavorite" _
  · rw [htree]; cases hasOpen <;> exact quickAccessHeader_openInSettings_iff isFavorite "setIsFavorite" _
  · rw [htree]; exact (quickAccessHeader_favorite_icon_bijection isFavorite "setIsFavorite" _).1
  · rw [htree]; exact (quickAccessHeader_favorite_icon_bijection isFavorite "setIsFavorite" _).2

end UiSettings.KotlinJvmVerification

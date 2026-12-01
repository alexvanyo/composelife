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

import proofs.KotlinJvmEquiv.ActionCardNavigationBarBaseUi

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open UiApp.ActionCardNavigationBarUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

private theorem navBar_ui_tree_speed_false :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState .speed))), (1, .i32 0),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi .speed false :=
  runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

private theorem navBar_ui_tree_speed_true :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState .speed))), (1, .i32 1),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi .speed true :=
  runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

private theorem navBar_ui_tree_edit_false :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState .edit))), (1, .i32 0),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi .edit false :=
  runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

private theorem navBar_ui_tree_edit_true :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState .edit))), (1, .i32 1),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi .edit true :=
  runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

private theorem navBar_ui_tree_settings_false :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState .settings))), (1, .i32 0),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi .settings false :=
  runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

private theorem navBar_ui_tree_settings_true :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState .settings))), (1, .i32 1),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi .settings true :=
  runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

/-- UI Theorem 1: End-to-end `ActionCardNavigationBar` bytecode composes all lifted child and singleton lambdas
    (threading JVM and Compose heaps) and emits the exact `actionCardNavBarUi` tree for every `(tab, isElevated)`. -/
theorem actionCardNavBar_ui_tree_equiv (tab : ActionCardTab) (isElevated : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState tab))), (1, .i32 (if isElevated then 1 else 0)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi tab isElevated := by
  cases tab <;> cases isElevated
  · exact navBar_ui_tree_speed_false
  · exact navBar_ui_tree_speed_true
  · exact navBar_ui_tree_edit_false
  · exact navBar_ui_tree_edit_true
  · exact navBar_ui_tree_settings_false
  · exact navBar_ui_tree_settings_true

/-- UI Theorem 2: High-level UI properties directly on the bytecode-emitted `ActionCardNavigationBar` tree:
    - Exactly 1 navigation tab is selected
    - All 3 interactive navigation items have accessible labels (verified via lifted `ComposableSingletons` text lambdas)
    - Filled icon matches active tab (mutual exclusion). -/
theorem actionCardNavBar_ui_properties (tab : ActionCardTab) (isElevated : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState tab))), (1, .i32 (if isElevated then 1 else 0)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      UiNode.countNodes (fun | .navigationBarItem true _ _ _ _ => true | _ => false) endSt.heap.rootNodes = 1 ∧
      UiNode.allInteractiveNodesAccessible endSt.heap.rootNodes = true ∧
      UiNode.hasIconWithDesc "Icons.Filled.Speed" "" endSt.heap.rootNodes = (tab == .speed) ∧
      UiNode.hasIconWithDesc "Icons.Filled.Edit" "" endSt.heap.rootNodes = (tab == .edit) ∧
      UiNode.hasIconWithDesc "Icons.Filled.Settings" "" endSt.heap.rootNodes = (tab == .settings) := by
  have ⟨endSt, hrun, htree⟩ := actionCardNavBar_ui_tree_equiv tab isElevated
  refine ⟨endSt, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htree]; exact actionCardNavBar_exactly_one_selected tab isElevated
  · rw [htree]; exact actionCardNavBar_all_accessible tab isElevated
  · rw [htree]; exact (actionCardNavBar_filled_icon_iff_selected tab isElevated).1
  · rw [htree]; exact (actionCardNavBar_filled_icon_iff_selected tab isElevated).2.1
  · rw [htree]; exact (actionCardNavBar_filled_icon_iff_selected tab isElevated).2.2

end UiApp.KotlinJvmVerification

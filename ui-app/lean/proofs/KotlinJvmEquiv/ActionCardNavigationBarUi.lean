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

private def navBarExpectedClickHeap : Jvm.JvmHeap NavBarExt :=
  { objects := #[
      .instance speedClickCls [("receiver", .ext (.user (.actionCardState 0)))],
      .instance editClickCls [("receiver", .ext (.user (.actionCardState 0)))],
      .instance settingsClickCls [("receiver", .ext (.user (.actionCardState 0)))]],
    statics := [
      ("com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt",
        "lambda$-476556645", .ext (.composableLambda 3818410651 navSingSettingsSig 6)),
      ("com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt",
        "lambda$1605994714", .ext (.composableLambda 1605994714 navSingEditSig 4)),
      ("com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt",
        "lambda$1867934115", .ext (.composableLambda 1867934115 navSingSpeedSig 2))] }

private def navBarRunSummary (tab : ActionCardTab) (elev : UInt32) :
    Option (NavBarVal × List UiNode × Jvm.JvmHeap NavBarExt) :=
  match Jvm.runJvmResFast (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog 0
      ActionCardNavigationBarKt_ActionCardNavigationBar_prog
      (initComposeState
        [(0, .ext (.user (.actionCardState 0))), (1, .i32 elev),
         (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
        (navBarInitHeap tab)) with
  | some (v, endSt) => some (v, endSt.heap.rootNodes, endSt.jvmHeap)
  | none => none

private theorem navBar_ui_run_case {tab : ActionCardTab} {elev : UInt32} {isElevated : Bool}
    (h : navBarRunSummary tab elev = some (.unit, actionCardNavBarUi tab isElevated, navBarExpectedClickHeap)) :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .i32 elev),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          (navBarInitHeap tab)) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi tab isElevated ∧
      endSt.jvmHeap = navBarExpectedClickHeap := by
  unfold navBarRunSummary at h
  cases hrun : Jvm.runJvmResFast (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog 0
      ActionCardNavigationBarKt_ActionCardNavigationBar_prog
      (initComposeState
        [(0, .ext (.user (.actionCardState 0))), (1, .i32 elev),
         (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
        (navBarInitHeap tab)) with
  | none => rw [hrun] at h; cases h
  | some p =>
    rw [hrun] at h
    rcases p with ⟨v, endSt⟩
    injection h with hp
    injection hp with hv hrest
    injection hrest with htree hjh
    subst hv
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hrun, htree, hjh⟩

private theorem navBar_ui_tree_speed_false :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .i32 0),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          (navBarInitHeap .speed)) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi .speed false ∧
      endSt.jvmHeap = navBarExpectedClickHeap :=
  navBar_ui_run_case rfl

private theorem navBar_ui_tree_speed_true :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .i32 1),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          (navBarInitHeap .speed)) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi .speed true ∧
      endSt.jvmHeap = navBarExpectedClickHeap :=
  navBar_ui_run_case rfl

private theorem navBar_ui_tree_edit_false :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .i32 0),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          (navBarInitHeap .edit)) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi .edit false ∧
      endSt.jvmHeap = navBarExpectedClickHeap :=
  navBar_ui_run_case rfl

private theorem navBar_ui_tree_edit_true :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .i32 1),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          (navBarInitHeap .edit)) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi .edit true ∧
      endSt.jvmHeap = navBarExpectedClickHeap :=
  navBar_ui_run_case rfl

private theorem navBar_ui_tree_settings_false :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .i32 0),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          (navBarInitHeap .settings)) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi .settings false ∧
      endSt.jvmHeap = navBarExpectedClickHeap :=
  navBar_ui_run_case rfl

private theorem navBar_ui_tree_settings_true :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .i32 1),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          (navBarInitHeap .settings)) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi .settings true ∧
      endSt.jvmHeap = navBarExpectedClickHeap :=
  navBar_ui_run_case rfl

private theorem actionCardNavBar_ui_tree_and_heap_equiv (tab : ActionCardTab) (isElevated : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .i32 (if isElevated then 1 else 0)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          (navBarInitHeap tab)) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi tab isElevated ∧
      endSt.jvmHeap = navBarExpectedClickHeap := by
  cases tab <;> cases isElevated
  · exact navBar_ui_tree_speed_false
  · exact navBar_ui_tree_speed_true
  · exact navBar_ui_tree_edit_false
  · exact navBar_ui_tree_edit_true
  · exact navBar_ui_tree_settings_false
  · exact navBar_ui_tree_settings_true

/-- UI Theorem 1: End-to-end `ActionCardNavigationBar` bytecode composes all lifted child and singleton lambdas
    (threading JVM and Compose heaps) and emits the exact `actionCardNavBarUi` tree for every `(tab, isElevated)`. -/
theorem actionCardNavBar_ui_tree_equiv (tab : ActionCardTab) (isElevated : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .i32 (if isElevated then 1 else 0)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          (navBarInitHeap tab)) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi tab isElevated := by
  obtain ⟨endSt, hrun, htree, _⟩ := actionCardNavBar_ui_tree_and_heap_equiv tab isElevated
  exact ⟨endSt, hrun, htree⟩

/-- UI Theorem 2: High-level UI properties directly on the bytecode-emitted `ActionCardNavigationBar` tree:
    - Exactly 1 navigation tab is selected
    - All 3 interactive navigation items have accessible labels (verified via lifted `ComposableSingletons` text lambdas)
    - Filled icon matches active tab (mutual exclusion). -/
theorem actionCardNavBar_ui_properties (tab : ActionCardTab) (isElevated : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .i32 (if isElevated then 1 else 0)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          (navBarInitHeap tab)) =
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

/-- UI Theorem 2b: End-to-end click dispatch directly on the 3 heap-allocated click-lambda instances
    constructed during `ActionCardNavigationBar` composition (verifying captured `actionCardState`
    in `endSt.jvmHeap` flows from `<init>` through `NavigationBarItem` to `invoke`). -/
theorem actionCardNavBar_composed_click_dispatch_equiv (tab : ActionCardTab) (isElevated : Bool) :
    ∃ compSt endSpeed endEdit endSettings,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .i32 (if isElevated then 1 else 0)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          (navBarInitHeap tab)) =
        some (.unit, compSt) ∧
      Jvm.runJvmRes navBarBaseHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_1_1_1_invoke_prog
        (initComposeState [(0, .heapRef 0)] (navBarInitHeap tab) compSt.jvmHeap) = some (.unit, endSpeed) ∧
      endSpeed.heap.user.clickedTab = some .speed ∧
      Jvm.runJvmRes navBarBaseHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_1_3_1_invoke_prog
        (initComposeState [(0, .heapRef 1)] (navBarInitHeap tab) compSt.jvmHeap) = some (.unit, endEdit) ∧
      endEdit.heap.user.clickedTab = some .edit ∧
      Jvm.runJvmRes navBarBaseHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_1_5_1_invoke_prog
        (initComposeState [(0, .heapRef 2)] (navBarInitHeap tab) compSt.jvmHeap) = some (.unit, endSettings) ∧
      endSettings.heap.user.clickedTab = some .settings := by
  obtain ⟨compSt, hrun, _, hjh⟩ := actionCardNavBar_ui_tree_and_heap_equiv tab isElevated
  refine ⟨compSt, ?_⟩
  rw [hjh]
  cases tab <;> exact ⟨_, _, _, hrun, rfl, rfl, rfl, rfl, rfl, rfl⟩

end UiApp.KotlinJvmVerification

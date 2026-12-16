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

import proofs.KotlinJvmEquiv.ActionCardNavigationBarSkipSettingsTrueUi

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open UiApp.ActionCardNavigationBarUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

private theorem navBar_pass2_skip (tab : ActionCardTab) (isElevated : Bool)
    (hp1 : NavBarHeap) (jh1 : Jvm.JvmHeap NavBarExt)
    (g : Compose.GroupEntry NavBarVal) (restGroups : List (Compose.GroupEntry NavBarVal))
    (restSlots : List NavBarVal)
    (hgrps : hp1.composer.groups = g :: restGroups)
    (hpath : g.path = [(0, 1817923386)])
    (hkey : g.key = 1817923386)
    (hdata : g.dataKey? = none)
    (hdirty : g.dirty = false)
    (htrace : hp1.composer.traceEnabled = false)
    (hslots : g.slots = .ext (.user (.actionCardState 0 tab)) :: .i32 (if isElevated then 1 else 0) :: .ext (.modifier []) :: restSlots) :
    ∃ st2,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (navBarInitState tab isElevated (beginRecomposeHeap hp1) jh1) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧
      st2.heap.rootNodes = [] := by
  cases hp1 with | mk comp fs rn lam nlam nis sk upd rc ra cd ts usr =>
  cases comp with | mk ins grps gs tco sc nsc tr =>
  cases g with | mk gp gk gdk gsl gdsl gdi gdd grd gdr grc =>
  dsimp only at hgrps hpath hkey hdata hdirty htrace hslots
  subst hgrps; subst hpath; subst hkey; subst hdata; subst hdirty; subst htrace; subst hslots
  cases tab <;> cases isElevated <;>
    exact ⟨_, Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl rfl, rfl, rfl⟩

/-- UI Theorem 4: Recomposition skipping soundness for `ActionCardNavigationBar`. -/
theorem actionCardNavBar_skipping_soundness (tab : ActionCardTab) (isElevated : Bool) :
    ∃ st1 st2,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (navBarInitState tab isElevated) =
        some (.unit, st1) ∧
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (navBarInitState tab isElevated (beginRecomposeHeap st1.heap) st1.jvmHeap) =
        some (.unit, st2) ∧
      st2.heap.skipped = true ∧
      st2.heap.rootNodes = [] := by
  have heval : navBarCheckPass1 tab isElevated = some (navBarExpectedPass1 tab isElevated) := by
    cases tab <;> cases isElevated
    · exact navBarCheckPass1_speed_false
    · exact navBarCheckPass1_speed_true
    · exact navBarCheckPass1_edit_false
    · exact navBarCheckPass1_edit_true
    · exact navBarCheckPass1_settings_false
    · exact navBarCheckPass1_settings_true
  unfold navBarCheckPass1 navBarExpectedPass1 at heval
  cases h1 : Jvm.runJvmResFast (navBarHooks navBarExecBody) 250
      ActionCardNavigationBarKt_ActionCardNavigationBar_prog 0
      ActionCardNavigationBarKt_ActionCardNavigationBar_prog
      (navBarInitState tab isElevated) with
  | none => simp [h1] at heval
  | some p1 =>
    rcases p1 with ⟨r1, st1⟩
    cases r1 <;> simp [h1] at heval
    cases hgrps : st1.heap.composer.groups with
    | nil => rw [hgrps] at heval; cases heval
    | cons g restGroups =>
      simp only [hgrps, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨hpath, hkey, hdata, hdirty, htrace, htake⟩
      cases hs0 : g.slots with
      | nil => simp [hs0] at htake
      | cons s0 l1 =>
        cases hs1 : l1 with
        | nil => simp [hs0, hs1] at htake
        | cons s1 l2 =>
          cases hs2 : l2 with
          | nil => simp [hs0, hs1, hs2] at htake
          | cons s2 restSlots =>
            simp only [hs0, hs1, hs2, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at htake
            rcases htake with ⟨rfl, rfl, rfl⟩
            have hslots : g.slots = .ext (.user (.actionCardState 0 tab)) ::
                .i32 (if isElevated then 1 else 0) :: .ext (.modifier []) :: restSlots := by
              rw [hs0, hs1, hs2]
            have ⟨st2, hrun2, hsk2, hrn2⟩ :=
              navBar_pass2_skip tab isElevated st1.heap st1.jvmHeap g restGroups restSlots
                hgrps hpath hkey hdata hdirty htrace hslots
            exact ⟨st1, st2, Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl h1, hrun2, hsk2, hrn2⟩

end UiApp.KotlinJvmVerification

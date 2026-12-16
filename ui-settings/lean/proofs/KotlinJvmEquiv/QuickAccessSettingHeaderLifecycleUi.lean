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

import proofs.KotlinJvmEquiv.QuickAccessSettingHeaderSkipTrueTrueUi

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open UiSettings.QuickAccessSettingHeaderUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private theorem qah_pass2_skip (isFavorite hasOpen : Bool)
    (hp1 : QahHeap) (jh1 : Jvm.JvmHeap QahExt)
    (g : Compose.GroupEntry QahVal) (restGroups : List (Compose.GroupEntry QahVal))
    (restSlots : List QahVal)
    (hgrps : hp1.composer.groups = g :: restGroups)
    (hpath : g.path = [(0, -563313641)])
    (hkey : g.key = -563313641)
    (hdata : g.dataKey? = none)
    (hdirty : g.dirty = false)
    (htrace : hp1.composer.traceEnabled = false)
    (hslots : g.slots = .i32 (if isFavorite then 1 else 0) :: .ext (.lambda "setIsFavorite" 0) ::
      .ext (.modifier []) :: (if hasOpen then .ext (.lambda "onOpenInSettings" 0) else .null) :: restSlots) :
    ∃ st2,
      Jvm.runJvmRes (qahHooks qahExecMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (qahInitState isFavorite hasOpen (beginRecomposeHeap hp1) jh1) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  cases hp1 with | mk comp fs rn lam nlam nis sk upd rc ra cd ts usr =>
  cases comp with | mk ins grps gs tco sc nsc tr =>
  cases g with | mk gp gk gdk gsl gdsl gdi gdd grd gdr grc =>
  dsimp only at hgrps hpath hkey hdata hdirty htrace hslots
  subst hgrps; subst hpath; subst hkey; subst hdata; subst hdirty; subst htrace; subst hslots
  cases isFavorite <;> cases hasOpen <;>
    exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

/-- UI Theorem 3: Slot-table recomposition skipping soundness across ALL `(isFavorite, hasOpen)` cases
    (including `openArg ≠ .null`!). -/
theorem quickAccessSettingHeader_skipping_soundness (isFavorite hasOpen : Bool) :
    ∃ st1 st2,
      Jvm.runJvmRes (qahHooks qahExecMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (qahInitState isFavorite hasOpen) = some (.unit, st1) ∧
      Jvm.runJvmRes (qahHooks qahExecMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (qahInitState isFavorite hasOpen (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  have heval : qahCheckPass1 isFavorite hasOpen = some (qahExpectedPass1 isFavorite hasOpen) := by
    cases isFavorite <;> cases hasOpen
    · exact qahCheckPass1_false_false
    · exact qahCheckPass1_false_true
    · exact qahCheckPass1_true_false
    · exact qahCheckPass1_true_true
  unfold qahCheckPass1 qahProjPass1 qahExpectedPass1 at heval
  cases h1 : Jvm.runJvmResFast (qahHooks qahExecMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog 0
      QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog (qahInitState isFavorite hasOpen) with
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
          | cons s2 l3 =>
            cases hs3 : l3 with
            | nil => simp [hs0, hs1, hs2, hs3] at htake
            | cons s3 restSlots =>
              simp only [hs0, hs1, hs2, hs3, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at htake
              rcases htake with ⟨rfl, rfl, rfl, rfl⟩
              have hslots : g.slots = .i32 (if isFavorite then 1 else 0) ::
                  .ext (.lambda "setIsFavorite" 0) :: .ext (.modifier []) ::
                  (if hasOpen then .ext (.lambda "onOpenInSettings" 0) else .null) :: restSlots := by
                rw [hs0, hs1, hs2, hs3]
              have ⟨st2, hrun2, hsk2, hn2⟩ :=
                qah_pass2_skip isFavorite hasOpen st1.heap st1.jvmHeap g restGroups restSlots
                  hgrps hpath hkey hdata hdirty htrace hslots
              exact ⟨st1, st2, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1, hrun2, hsk2, hn2⟩

end UiSettings.KotlinJvmVerification

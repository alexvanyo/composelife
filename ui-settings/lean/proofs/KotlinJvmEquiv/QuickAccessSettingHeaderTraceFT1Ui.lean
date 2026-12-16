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

import proofs.KotlinJvmEquiv.QuickAccessSettingHeaderTraceFFUi

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open UiSettings.QuickAccessSettingHeaderUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private def qahTraceOpenMidLocals (isFavorite : Bool) : Nat → QahVal :=
  let init := (initComposeState
    [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext (.lambda "setIsFavorite" 0)),
     (2, .ext (.modifier [])), (3, .ext (.lambda "onOpenInSettings" 0)),
     (4, .ext .composer), (5, .i32 0), (6, .i32 0)] qahTraceHeap).locals
  let stores : List (Nat × QahVal) :=
    [(4, .ext .composer), (7, .i32 0), (7, .i32 4), (7, .i32 36), (7, .i32 292), (7, .i32 2340),
     (8, .ext (.modifier [.fillMaxWidth none])), (10, .ext (.alignment "CenterVertically")),
     (11, .ext .composer), (12, .i32 384), (13, .i32 0), (9, .ext (.arrangement "Start")),
     (14, .ext (.measurePolicy "Row")), (15, .ext (.modifier [.fillMaxWidth none])),
     (16, .ext (.measurePolicy "Row")), (17, .ext .composer), (18, .i32 0), (19, .i32 0),
     (20, .i32 0), (21, .ext .compositionLocalMap), (22, .ext (.modifier [.fillMaxWidth none])),
     (23, .ext .composeUiNodeConstructor), (24, .ext .composer), (25, .i32 0), (26, .i32 0),
     (27, .ext .composer), (28, .i32 0), (29, .i32 0), (30, .ext .composer), (31, .i32 0),
     (32, .i32 6), (33, .ext .composer), (34, .ext .rowScope), (35, .i32 0)]
  stores.foldl (fun f (k, v) => Jvm.setLocal f k v) init

def qahTraceOpenMidState (isFavorite : Bool) : Jvm.JvmState QahExt QahHeap :=
  ⟨356, [], qahTraceOpenMidLocals isFavorite,
    ({} : Jvm.JvmHeap QahExt).setStatic
      "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt"
      "lambda$1125326365"
      (.ext (.composableLambda 1125326365 qahSing1125Sig 1)),
    { composer := {
        inserting := true
        groups :=
          [{ path := [(0, -563313641)], key := -563313641,
             slots := [.i32 (if isFavorite then 1 else 0), .ext (.lambda "setIsFavorite" 0),
               .ext (.modifier []), .ext (.lambda "onOpenInSettings" 0)] },
           { path := [(0, -832611533), (0, -563313641)], key := -832611533,
             slots := [.ext (.composableLambda 2963169843 qahLam00Sig 2 2), .ext .tooltipScope] }]
        groupStack :=
          [{ path := [(0, -832611533), (0, -563313641)], key := -832611533, kind := .replace, cursor := 2,
             prevInserting := true },
           { path := [(0, -563313641)], key := -563313641, kind := .restart, cursor := 4, nextChildOrdinal := 1,
             prevInserting := true }]
        topChildOrdinal := 1
        traceEnabled := true }
      frameStack :=
        [{ kind := "Row", mods := [.fillMaxWidth none],
           children :=
             [.divider [.weight 1065353216],
              .tooltipBox
                [.plainTooltip [] [.text "OpenInSettings" []]] []
                [.iconButton "onOpenInSettings" [] [.icon "Icons.Filled.OpenInFull" (some "OpenInSettings") []]]] }]
      lambdas :=
        [(3, qahSing994Sig, []),
         (2, qahLam00Sig, [.ext (.lambda "onOpenInSettings" 0)]),
         (1, qahSing1125Sig, []),
         (0, qahSingNeg768Sig, [])]
      nextLambdaId := 4
      user := () }⟩

def qahProjRes (r : Option (QahVal × Jvm.JvmState QahExt QahHeap)) :
    Option (QahVal × List UiNode × Bool × Bool) :=
  match r with
  | some (ret, endSt) => some (ret, endSt.heap.rootNodes, endSt.heap.skipped, endSt.heap.updateScopeLambda.isSome)
  | none => none

theorem qah_of_proj_eq {prog : List Jvm.JvmInstr} {fuel : Nat}
    {st : Jvm.JvmState QahExt QahHeap} {nodes : List UiNode}
    (hpc : st.pc = 0)
    (h : qahProjRes (Jvm.runJvmResFast (qahHooks qahExecMid) fuel prog 0 prog st) =
      some (.unit, nodes, false, true)) :
    ∃ endSt, Jvm.runJvmRes (qahHooks qahExecMid) fuel prog st = some (.unit, endSt) ∧
      endSt.heap.rootNodes = nodes := by
  cases hr : Jvm.runJvmResFast (qahHooks qahExecMid) fuel prog 0 prog st with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨r, endSt⟩
    simp only [qahProjRes, hr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, htree, _, _⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ hpc rfl hr, htree⟩

theorem qah_trace_ft_half1 (f : Nat) :
    Jvm.runJvmResFast (qahHooks qahExecMid) (f + 333) QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog 0
      QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
      (initComposeState
        [(0, .i32 0), (1, .ext (.lambda "setIsFavorite" 0)), (2, .ext (.modifier [])),
         (3, .ext (.lambda "onOpenInSettings" 0)), (4, .ext .composer), (5, .i32 0), (6, .i32 0)] qahTraceHeap) =
    Jvm.runJvmResFast (qahHooks qahExecMid) f QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog 356
      (QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog.drop 356)
      (qahTraceOpenMidState false) := rfl

end UiSettings.KotlinJvmVerification

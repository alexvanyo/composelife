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

import Jvm.Proofs
import ComposeJvmSemantics
import KotlinJvmBytecode

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

/-- Domain extension for `FullscreenSettingsPaneKt`. -/
inductive FullscreenUserExt where
  | detailPaneCtx
  | listPaneState (showList showDetail : Bool)
  | detailPaneState
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap for `FullscreenSettingsPaneKt`. -/
structure FullscreenUserHeap where
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev FullscreenExt := ComposeExt FullscreenUserExt
abbrev FullscreenHeap := ComposeHeap FullscreenUserExt FullscreenUserHeap
abbrev FullscreenVal := Jvm.JvmVal FullscreenExt

private def fsLam0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt.FullscreenSettingsPane$lambda$0:(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def fsLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt.FullscreenSettingsPane$lambda$1:(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def fsLam2Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt.FullscreenSettingsPane$lambda$2:(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def fsUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState", "isListVisible" => some 0
  | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState", "isDetailVisible" => some 0
  | "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt", "ListDetailPaneScaffold" => some 9
  | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt", "FullscreenSettingsListPane" => some 7
  | "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt", "FullscreenSettingsDetailPane" => some 5
  | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt", "FullscreenSettingsPane" => some 9
  | "LambdaMetafactory", m =>
    if m == fsLam0Sig || m == fsLam1Sig then some 3
    else if m == fsLam2Sig then some 8
    else none
  | _, _ => none

/-- Compositional hooks for `FullscreenSettingsPaneKt`: `runSlot` executes `listContent` / `detailContent` lambdas. -/
def fullscreenHooks (runSlot : String → List FullscreenVal → List UiNode) :
    Jvm.JvmHooks FullscreenExt FullscreenHeap :=
  mkComposeHooks
    (userArity := fsUserArity)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState", "isListVisible",
          [.ext (.user (.listPaneState sl _))] =>
        some (some (.i32 (if sl then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState", "isDetailVisible",
          [.ext (.user (.listPaneState _ sd))] =>
        some (some (.i32 (if sd then 1 else 0)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt", "ListDetailPaneScaffold",
          [showListVal, showDetailVal, listLam, detailLam, onBackVal, modVal, _, _, _] =>
        let sl := extractBool showListVal
        let sd := extractBool showDetailVal
        let listNodes :=
          match listLam with
          | .ext (.composableLambda _ t capId) =>
            let caps := match getLambda? st.heap capId with | some (_, cs) => cs | none => []
            if sl then runSlot t caps else []
          | _ => []
        let detailNodes :=
          match detailLam with
          | .ext (.composableLambda _ t capId) =>
            let caps := match getLambda? st.heap capId with | some (_, cs) => cs | none => []
            if sd then runSlot t caps else []
          | _ => []
        let props :=
          [ ("showList", if sl then "true" else "false"),
            ("showDetail", if sd then "true" else "false"),
            ("onBack", (extractStr? onBackVal).getD "") ]
        let node := UiNode.custom "ListDetailPaneScaffold" props (extractMods modVal) (listNodes ++ detailNodes)
        some (none, st.jvmHeap, emitNode st.heap node)
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt", "FullscreenSettingsListPane",
          [.ext (.user (.listPaneState _ _)), setCatVal, onBackVal, modVal, _, _, _] =>
        match extractStr? setCatVal, extractStr? onBackVal, extractMods? modVal with
        | some sc, some ob, some ms =>
          some (none, st.jvmHeap,
            emitNode st.heap (.custom "FullscreenSettingsListPane" [("setCat", sc), ("onBack", ob)] ms []))
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt", "FullscreenSettingsDetailPane",
          [.ext (.user .detailPaneCtx), .ext (.user .detailPaneState), onBackVal, _, _] =>
        match extractStr? onBackVal with
        | some ob =>
          some (none, st.jvmHeap,
            emitNode st.heap (.custom "FullscreenSettingsDetailPane" [("onBack", ob)] [] []))
        | none => none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt", "FullscreenSettingsPane", _ =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | _, _, _ => none)

/-- Base hooks for child slot lambdas and `updateScope`. -/
def fullscreenBaseHooks : Jvm.JvmHooks FullscreenExt FullscreenHeap :=
  fullscreenHooks (fun _ _ => [])

/-- Real lifted execution of `listContent` (`lambda$0`) and `detailContent` (`lambda$1`). -/
def fullscreenExecSlot (target : String) (caps : List FullscreenVal) : List UiNode :=
  if target == fsLam0Sig then
    match caps with
    | [ls, setCat, onBack] =>
      match Jvm.runJvmRes fullscreenBaseHooks 80 FullscreenSettingsPaneKt_FullscreenSettingsPane_lambda_0_prog
          (initComposeState [(0, ls), (1, setCat), (2, onBack), (3, .ext .composer), (4, .i32 0)]) with
      | some (_, endSt) => endSt.heap.rootNodes
      | none => []
    | _ => []
  else if target == fsLam1Sig then
    match caps with
    | [ctx, ds, onBack] =>
      match Jvm.runJvmRes fullscreenBaseHooks 80 FullscreenSettingsPaneKt_FullscreenSettingsPane_lambda_1_prog
          (initComposeState [(0, ctx), (1, ds), (2, onBack), (3, .ext .composer), (4, .i32 0)]) with
      | some (_, endSt) => endSt.heap.rootNodes
      | none => []
    | _ => []
  else []

theorem fullscreen_lam0_equiv (showList showDetail : Bool) :
    ∃ endSt,
      Jvm.runJvmRes fullscreenBaseHooks 80 FullscreenSettingsPaneKt_FullscreenSettingsPane_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.listPaneState showList showDetail))),
           (1, .ext (.lambda "setCat" 0)), (2, .ext (.lambda "onBack" 0)),
           (3, .ext .composer), (4, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "FullscreenSettingsListPane" [("setCat", "setCat"), ("onBack", "onBack")] [] []] := by
  cases showList <;> cases showDetail <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem fullscreen_lam1_equiv :
    ∃ endSt,
      Jvm.runJvmRes fullscreenBaseHooks 80 FullscreenSettingsPaneKt_FullscreenSettingsPane_lambda_1_prog
        (initComposeState
          [(0, .ext (.user .detailPaneCtx)), (1, .ext (.user .detailPaneState)),
           (2, .ext (.lambda "onBack" 0)), (3, .ext .composer), (4, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.custom "FullscreenSettingsDetailPane" [("onBack", "onBack")] [] []] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

private theorem fullscreen_outer_equiv (runSlot : String → List FullscreenVal → List UiNode)
    (showList showDetail : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (fullscreenHooks runSlot) 300 FullscreenSettingsPaneKt_FullscreenSettingsPane_prog
        (initComposeState
          [(0, .ext (.user .detailPaneCtx)), (1, .ext (.user (.listPaneState showList showDetail))),
           (2, .ext (.user .detailPaneState)), (3, .ext (.lambda "onBack" 0)),
           (4, .ext (.lambda "setCat" 0)), (5, .ext (.modifier [])),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "ListDetailPaneScaffold"
          [("showList", if showList then "true" else "false"),
           ("showDetail", if showDetail then "true" else "false"),
           ("onBack", "onBack")] []
          ((if showList then
              runSlot fsLam0Sig [.ext (.user (.listPaneState showList showDetail)), .ext (.lambda "setCat" 0), .ext (.lambda "onBack" 0)]
            else []) ++
           (if showDetail then
              runSlot fsLam1Sig [.ext (.user .detailPaneCtx), .ext (.user .detailPaneState), .ext (.lambda "onBack" 0)]
            else []))] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases showList <;> cases showDetail <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

private theorem fullscreenExecSlot_0 (sl sd : Bool) :
    fullscreenExecSlot fsLam0Sig
      [.ext (.user (.listPaneState sl sd)), .ext (.lambda "setCat" 0), .ext (.lambda "onBack" 0)] =
    [.custom "FullscreenSettingsListPane" [("setCat", "setCat"), ("onBack", "onBack")] [] []] := by
  have ⟨s, hr, hn⟩ := fullscreen_lam0_equiv sl sd
  unfold fullscreenExecSlot
  simp only [beq_self_eq_true, ↓reduceIte, hr, hn]

private theorem fullscreenExecSlot_1 :
    fullscreenExecSlot fsLam1Sig
      [.ext (.user .detailPaneCtx), .ext (.user .detailPaneState), .ext (.lambda "onBack" 0)] =
    [.custom "FullscreenSettingsDetailPane" [("onBack", "onBack")] [] []] := by
  have ⟨s, hr, hn⟩ := fullscreen_lam1_equiv
  have hne : (fsLam1Sig == fsLam0Sig) = false := rfl
  unfold fullscreenExecSlot
  simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hr, hn]

/-- UI Theorem 1: End-to-end `FullscreenSettingsPane` composes both lifted pane lambdas and renders
    `FullscreenSettingsListPane` iff `showList` and `FullscreenSettingsDetailPane` iff `showDetail`,
    forwarding `setCat` and `onBack`. -/
theorem fullscreenSettingsPane_endToEnd_equiv (showList showDetail : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (fullscreenHooks fullscreenExecSlot) 300 FullscreenSettingsPaneKt_FullscreenSettingsPane_prog
        (initComposeState
          [(0, .ext (.user .detailPaneCtx)), (1, .ext (.user (.listPaneState showList showDetail))),
           (2, .ext (.user .detailPaneState)), (3, .ext (.lambda "onBack" 0)),
           (4, .ext (.lambda "setCat" 0)), (5, .ext (.modifier [])),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "ListDetailPaneScaffold"
          [("showList", if showList then "true" else "false"),
           ("showDetail", if showDetail then "true" else "false"),
           ("onBack", "onBack")] []
          ((if showList then [.custom "FullscreenSettingsListPane" [("setCat", "setCat"), ("onBack", "onBack")] [] []] else []) ++
           (if showDetail then [.custom "FullscreenSettingsDetailPane" [("onBack", "onBack")] [] []] else []))] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  have ⟨endSt, hr, hn, hu⟩ := fullscreen_outer_equiv fullscreenExecSlot showList showDetail
  refine ⟨endSt, hr, ?_, hu⟩
  rw [hn, fullscreenExecSlot_0, fullscreenExecSlot_1]

/-- UI Theorem 2: `updateScope` lambda (`lambda$2`) re-invokes `FullscreenSettingsPane`. -/
theorem fullscreenSettingsPane_recompose_equiv :
    ∃ endSt,
      Jvm.runJvmRes fullscreenBaseHooks 30 FullscreenSettingsPaneKt_FullscreenSettingsPane_lambda_2_prog
        (initComposeState
          [(0, .ext (.user .detailPaneCtx)), (1, .ext (.user (.listPaneState true true))),
           (2, .ext (.user .detailPaneState)), (3, .ext (.lambda "onBack" 0)),
           (4, .ext (.lambda "setCat" 0)), (5, .ext (.modifier [])),
           (6, .i32 0), (7, .i32 0), (8, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1 :=
  ⟨_, rfl, rfl⟩

end UiSettings.KotlinJvmVerification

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
import models.QuickAccessSettingHeaderUiModel
import theorems.QuickAccessSettingHeaderUiModelTheorems

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open UiSettings.QuickAccessSettingHeaderUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Domain extension for `QuickAccessSettingHeaderKt` Compose UI bytecode verification. -/
inductive QahUserExt where
  | stringsSingleton
  | singletonsObj
  | paramStr (key : String)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap for `QuickAccessSettingHeaderKt`. -/
structure QahUserHeap where
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev QahExt := ComposeExt QahUserExt
abbrev QahHeap := ComposeHeap QahUserExt QahUserHeap
abbrev QahVal := Jvm.JvmVal QahExt

private def qahLam00Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt.QuickAccessSettingHeader$lambda$0$0:(Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def qahLam01Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt.QuickAccessSettingHeader$lambda$0$1:(ZLandroidx/compose/material3/TooltipScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def qahLam010Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt.QuickAccessSettingHeader$lambda$0$1$0:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def qahLam02Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt.QuickAccessSettingHeader$lambda$0$2:(ZLkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def qahLam020Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt.QuickAccessSettingHeader$lambda$0$2$0:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def qahLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt.QuickAccessSettingHeader$lambda$1:(ZLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function0;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def qahUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getAddSettingToQuickAccess" => some 1
  | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getRemoveSettingFromQuickAccess" => some 1
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt", "parameterizedStringResource" => some 3
  | "com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt", "QuickAccessSettingHeader" => some 7
  | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt",
      "getLambda$-768061621$ComposeLife_ui_settings" => some 0
  | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt",
      "getLambda$994310481$ComposeLife_ui_settings" => some 0
  | "LambdaMetafactory", m =>
    if m == qahLam00Sig || m == qahLam01Sig || m == qahLam010Sig || m == qahLam020Sig then some 1
    else if m == qahLam02Sig then some 2
    else if m == qahLam1Sig then some 6
    else none
  | _, _ => none

/-- Compositional hooks for `QuickAccessSettingHeaderKt`: `runChild` executes a child composable
    lambda `(target, captures)` and returns its emitted `List UiNode`. -/
def qahHooks (runChild : String → List QahVal → List UiNode) : Jvm.JvmHooks QahExt QahHeap :=
  mkComposeHooks
    (userArity := qahUserArity)
    (userGetStatic := fun _ cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/settings/resources/Strings", "INSTANCE" =>
        some (.ext (.user .stringsSingleton))
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt", "INSTANCE" =>
        some (.ext (.user .singletonsObj))
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable" =>
        some (.i32 0)
      | _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getAddSettingToQuickAccess", _ =>
        some (some (.ext (.user (.paramStr "AddSettingToQuickAccess"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getRemoveSettingFromQuickAccess", _ =>
        some (some (.ext (.user (.paramStr "RemoveSettingFromQuickAccess"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
          "parameterizedStringResource", [.ext (.user (.paramStr k)), _, _] =>
        some (some (.str k), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt", "QuickAccessSettingHeader", _ =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt",
          "getLambda$-768061621$ComposeLife_ui_settings", _ =>
        some (some (.ext (.lambda "openInSettingsTooltip" 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt",
          "getLambda$994310481$ComposeLife_ui_settings", _ =>
        some (some (.ext (.lambda "openInSettingsIcon" 0)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (invokeComposableLambda := fun target caps _ jh hp =>
      match target with
      | "openInSettingsTooltip" =>
        some (jh, emitNode hp (.plainTooltip [] [.text "OpenInSettings" []]))
      | "openInSettingsIcon" =>
        some (jh, emitNode hp (.icon "Icons.Filled.OpenInFull" (some "OpenInSettings") []))
      | _ =>
        let ns := runChild target caps
        let hp' :=
          match hp.frameStack with
          | f :: rest => { hp with frameStack := { f with children := f.children ++ ns } :: rest }
          | [] => { hp with rootNodes := hp.rootNodes ++ ns }
        some (jh, hp'))

/-- Base (non-recursive) hooks for leaf lambdas (`lambda$0$1$0`, `lambda$0$2$0`, `lambda$0$0`, `lambda$1`). -/
def qahBaseHooks : Jvm.JvmHooks QahExt QahHeap :=
  qahHooks (fun _ _ => [])

/-- Real lifted execution of the innermost lambdas (`lambda$0$1$0` and `lambda$0$2$0`). -/
def qahExecLeaf (target : String) (caps : List QahVal) : List UiNode :=
  match caps with
  | [isFavVal] =>
    if target == qahLam010Sig then
      match Jvm.runJvmRes qahBaseHooks 100 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_1_0_prog
          (initComposeState [(0, isFavVal), (1, .ext .composer), (2, .i32 0)]) with
      | some (_, endSt) => endSt.heap.rootNodes
      | none => []
    else if target == qahLam020Sig then
      match Jvm.runJvmRes qahBaseHooks 100 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_2_0_prog
          (initComposeState [(0, isFavVal), (1, .ext .composer), (2, .i32 0)]) with
      | some (_, endSt) => endSt.heap.rootNodes
      | none => []
    else []
  | _ => []

/-- Real lifted execution of the mid-level lambdas (`lambda$0$0`, `lambda$0$1`, `lambda$0$2`). -/
def qahExecMid (target : String) (caps : List QahVal) : List UiNode :=
  if target == qahLam00Sig then
    match caps with
    | [openCb] =>
      match Jvm.runJvmRes qahBaseHooks 100 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_0_prog
          (initComposeState [(0, openCb), (1, .ext .composer), (2, .i32 0)]) with
      | some (_, endSt) => endSt.heap.rootNodes
      | none => []
    | _ => []
  else if target == qahLam01Sig then
    match caps with
    | [isFavVal] =>
      match Jvm.runJvmRes (qahHooks qahExecLeaf) 120 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_1_prog
          (initComposeState [(0, isFavVal), (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 0)]) with
      | some (_, endSt) => endSt.heap.rootNodes
      | none => []
    | _ => []
  else if target == qahLam02Sig then
    match caps with
    | [isFavVal, setFavCb] =>
      match Jvm.runJvmRes (qahHooks qahExecLeaf) 120 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_2_prog
          (initComposeState [(0, isFavVal), (1, setFavCb), (2, .ext .composer), (3, .i32 0)]) with
      | some (_, endSt) => endSt.heap.rootNodes
      | none => []
    | _ => []
  else []

private theorem qah_lam010_equiv (isFavorite : Bool) :
    ∃ endSt,
      Jvm.runJvmRes qahBaseHooks 100 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_1_0_prog
        (initComposeState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext .composer), (2, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text (if isFavorite then "RemoveSettingFromQuickAccess" else "AddSettingToQuickAccess") []] := by
  cases isFavorite <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

private theorem qah_lam020_equiv (isFavorite : Bool) :
    ∃ endSt,
      Jvm.runJvmRes qahBaseHooks 100 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_2_0_prog
        (initComposeState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext .composer), (2, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [if isFavorite then
          .icon "Icons.Filled.Bookmark" (some "RemoveSettingFromQuickAccess") []
         else
          .icon "Icons.Outlined.BookmarkBorder" (some "AddSettingToQuickAccess") []] := by
  cases isFavorite <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

private theorem qah_lam00_equiv :
    ∃ endSt,
      Jvm.runJvmRes qahBaseHooks 100 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_0_prog
        (initComposeState [(0, .ext (.lambda "onOpenInSettings" 0)), (1, .ext .composer), (2, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.iconButton "onOpenInSettings" [] [.icon "Icons.Filled.OpenInFull" (some "OpenInSettings") []]] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

private theorem qah_lam01_outer (runLeaf : String → List QahVal → List UiNode) (isFavorite : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (qahHooks runLeaf) 120 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_1_prog
        (initComposeState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.plainTooltip [] (runLeaf qahLam010Sig [.i32 (if isFavorite then 1 else 0)])] := by
  cases isFavorite <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

private theorem qah_lam02_outer (runLeaf : String → List QahVal → List UiNode) (isFavorite : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (qahHooks runLeaf) 120 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_2_prog
        (initComposeState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext (.lambda "setIsFavorite" 0)), (2, .ext .composer), (3, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.iconToggleButton isFavorite "setIsFavorite" [] (runLeaf qahLam020Sig [.i32 (if isFavorite then 1 else 0)])] := by
  cases isFavorite <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

private theorem qah_outer_equiv (runMid : String → List QahVal → List UiNode) (isFavorite hasOpen : Bool) :
    let openArg : QahVal := if hasOpen then .ext (.lambda "onOpenInSettings" 0) else .null
    let openNodes : List UiNode :=
      if hasOpen then
        [.tooltipBox [.plainTooltip [] [.text "OpenInSettings" []]] [] (runMid qahLam00Sig [.ext (.lambda "onOpenInSettings" 0)]),
         .divider [.widthDp (Jvm.i32ToFloat32 16).toBits]]
      else []
    let favTip := runMid qahLam01Sig [.i32 (if isFavorite then 1 else 0)]
    let favBtn := runMid qahLam02Sig [.i32 (if isFavorite then 1 else 0), .ext (.lambda "setIsFavorite" 0)]
    ∃ endSt,
      Jvm.runJvmRes (qahHooks runMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (initComposeState
          [(0, .i32 (if isFavorite then 1 else 0)),
           (1, .ext (.lambda "setIsFavorite" 0)),
           (2, .ext (.modifier [])),
           (3, openArg),
           (4, .ext .composer),
           (5, .i32 0),
           (6, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.layout "Row" [.fillMaxWidth none]
          ([.divider [.weight (Float32.ofBits 0x3f800000).toBits]] ++
           openNodes ++
           [.tooltipBox favTip [] favBtn,
            .divider [.widthDp (Jvm.i32ToFloat32 16).toBits]])] := by
  cases isFavorite <;> cases hasOpen <;> exact runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

/-- UI Theorem 1: End-to-end `QuickAccessSettingHeader` bytecode composes all lifted child lambdas
    and emits the exact `quickAccessHeaderUi` tree for every `(isFavorite, hasOpenInSettings)` combination. -/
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
  have hne01_00 : (qahLam01Sig == qahLam00Sig) = false := rfl
  have hne02_00 : (qahLam02Sig == qahLam00Sig) = false := rfl
  have hne02_01 : (qahLam02Sig == qahLam01Sig) = false := rfl
  have hne020_010 : (qahLam020Sig == qahLam010Sig) = false := rfl
  cases isFavorite
  · cases hasOpen
    · have ⟨endSt, hrun, htree⟩ := qah_outer_equiv qahExecMid false false
      have ⟨s010, h010, hn010⟩ := qah_lam010_equiv false
      have ⟨s020, h020, hn020⟩ := qah_lam020_equiv false
      have ⟨s01, h01, hn01⟩ := qah_lam01_outer qahExecLeaf false
      have ⟨s02, h02, hn02⟩ := qah_lam02_outer qahExecLeaf false
      simp only [Bool.false_eq_true, ↓reduceIte] at h01 h02 h010 h020
      refine ⟨endSt, hrun, ?_⟩
      rw [htree]
      simp only [qahExecMid, qahExecLeaf, beq_self_eq_true, hne01_00, hne02_00, hne02_01, hne020_010,
        Bool.false_eq_true, ↓reduceIte, h01, hn01, h02, hn02, h010, hn010, h020, hn020,
        quickAccessHeaderUi, List.cons_append, List.nil_append]
    · have ⟨endSt, hrun, htree⟩ := qah_outer_equiv qahExecMid false true
      have ⟨s00, h00, hn00⟩ := qah_lam00_equiv
      have ⟨s010, h010, hn010⟩ := qah_lam010_equiv false
      have ⟨s020, h020, hn020⟩ := qah_lam020_equiv false
      have ⟨s01, h01, hn01⟩ := qah_lam01_outer qahExecLeaf false
      have ⟨s02, h02, hn02⟩ := qah_lam02_outer qahExecLeaf false
      simp only [Bool.false_eq_true, ↓reduceIte] at h01 h02 h010 h020
      refine ⟨endSt, hrun, ?_⟩
      rw [htree]
      simp only [qahExecMid, qahExecLeaf, beq_self_eq_true, hne01_00, hne02_00, hne02_01, hne020_010,
        Bool.false_eq_true, ↓reduceIte, h00, hn00, h01, hn01, h02, hn02, h010, hn010, h020, hn020,
        quickAccessHeaderUi, List.cons_append, List.nil_append]
  · cases hasOpen
    · have ⟨endSt, hrun, htree⟩ := qah_outer_equiv qahExecMid true false
      have ⟨s010, h010, hn010⟩ := qah_lam010_equiv true
      have ⟨s020, h020, hn020⟩ := qah_lam020_equiv true
      have ⟨s01, h01, hn01⟩ := qah_lam01_outer qahExecLeaf true
      have ⟨s02, h02, hn02⟩ := qah_lam02_outer qahExecLeaf true
      simp only [↓reduceIte] at h01 h02 h010 h020
      refine ⟨endSt, hrun, ?_⟩
      rw [htree]
      simp only [qahExecMid, qahExecLeaf, beq_self_eq_true, hne01_00, hne02_00, hne02_01, hne020_010,
        Bool.false_eq_true, ↓reduceIte, h01, hn01, h02, hn02, h010, hn010, h020, hn020,
        quickAccessHeaderUi, List.cons_append, List.nil_append]
    · have ⟨endSt, hrun, htree⟩ := qah_outer_equiv qahExecMid true true
      have ⟨s00, h00, hn00⟩ := qah_lam00_equiv
      have ⟨s010, h010, hn010⟩ := qah_lam010_equiv true
      have ⟨s020, h020, hn020⟩ := qah_lam020_equiv true
      have ⟨s01, h01, hn01⟩ := qah_lam01_outer qahExecLeaf true
      have ⟨s02, h02, hn02⟩ := qah_lam02_outer qahExecLeaf true
      simp only [↓reduceIte] at h01 h02 h010 h020
      refine ⟨endSt, hrun, ?_⟩
      rw [htree]
      simp only [qahExecMid, qahExecLeaf, beq_self_eq_true, hne01_00, hne02_00, hne02_01, hne020_010,
        Bool.false_eq_true, ↓reduceIte, h00, hn00, h01, hn01, h02, hn02, h010, hn010, h020, hn020,
        quickAccessHeaderUi, List.cons_append, List.nil_append]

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

/-- UI Theorem 3: Recomposition skipping soundness — when `forceCompose = false`, `QuickAccessSettingHeader`
    calls `skipToGroupEnd()` and emits zero UI nodes. -/
theorem quickAccessSettingHeader_skipping_soundness (runMid : String → List QahVal → List UiNode) (isFavorite : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (qahHooks runMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (initComposeState
          [(0, .i32 (if isFavorite then 1 else 0)),
           (1, .ext (.lambda "setIsFavorite" 0)),
           (2, .ext (.modifier [])),
           (3, .null),
           (4, .ext .composer),
           (5, .i32 0),
           (6, .i32 0)]
          { forceCompose := false, user := default }) =
        some (.unit, endSt) ∧
      endSt.heap.skipped = true ∧ endSt.heap.rootNodes = [] := by
  cases isFavorite <;> exact runComposeUi_skipping (hasUpd := true) rfl rfl

/-- UI Theorem 4: `updateScope` recomposition lambda (`lambda$1`) re-invokes `QuickAccessSettingHeader`. -/
theorem quickAccessSettingHeader_updateScope_lambda_equiv :
    ∃ endSt,
      Jvm.runJvmRes qahBaseHooks 30 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_1_prog
        (initComposeState
          [(0, .i32 1), (1, .ext (.lambda "setIsFavorite" 0)), (2, .ext (.modifier [])),
           (3, .null), (4, .i32 0), (5, .i32 0), (6, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1 :=
  ⟨_, rfl, rfl⟩

end UiSettings.KotlinJvmVerification

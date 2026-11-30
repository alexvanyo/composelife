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

abbrev QahExt := ComposeExt QahUserExt
abbrev QahHeap := ComposeHeap QahUserExt Unit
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

private def qahSing1125Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt.lambda_1125326365$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def qahSingNeg768Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt.lambda__768061621$lambda$0:(Landroidx/compose/material3/TooltipScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def qahSing994Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt.lambda_994310481$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Compositional hooks for `QuickAccessSettingHeaderKt` and `ComposableSingletons$QuickAccessSettingHeaderKt`:
    `runChild` executes a child composable lambda `(target, captures)` and returns its emitted `List UiNode`. -/
def qahHooks (runChild : String → List QahVal → List UiNode) : Jvm.JvmHooks QahExt QahHeap :=
  mkComposeHooks
    (descArity := liftedDescArity)
    (userGetStatic := fun st cls field _ =>
      match st.jvmHeap.getStatic? cls field with
      | some v => some v
      | none =>
        match cls, field with
        | "com/alexvanyo/composelife/ui/settings/resources/Strings", "INSTANCE" =>
          some (.ext (.user .stringsSingleton))
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt", "INSTANCE" =>
          some (.ext (.user .singletonsObj))
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt", "lambda$1125326365" =>
          some (.ext (.composableLambda 1125326365 qahSing1125Sig 0))
        | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable" =>
          some (.i32 0)
        | _, _ => none)
    (userInvokeSpecial := fun st cls method _ _ =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt", "<init>" =>
        some (none, st.jvmHeap, st.heap)
      | _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getAddSettingToQuickAccess", _ =>
        some (some (.ext (.user (.paramStr "AddSettingToQuickAccess"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getRemoveSettingFromQuickAccess", _ =>
        some (some (.ext (.user (.paramStr "RemoveSettingFromQuickAccess"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getOpenInSettings", _ =>
        some (some (.ext (.user (.paramStr "OpenInSettings"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
          "parameterizedStringResource", [.ext (.user (.paramStr k)), _, _] =>
        some (some (.str k), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt", "QuickAccessSettingHeader", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap)
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt",
          "getLambda$1125326365$ComposeLife_ui_settings", _ =>
        let (id, hp') := allocLambda st.heap qahSing1125Sig []
        some (some (.ext (.composableLambda 1125326365 qahSing1125Sig id)), st.jvmHeap, hp')
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt",
          "getLambda$-768061621$ComposeLife_ui_settings", _ =>
        let (id, hp') := allocLambda st.heap qahSingNeg768Sig []
        some (some (.ext (.composableLambda 3526905675 qahSingNeg768Sig id)), st.jvmHeap, hp')
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt",
          "getLambda$994310481$ComposeLife_ui_settings", _ =>
        let (id, hp') := allocLambda st.heap qahSing994Sig []
        some (some (.ext (.composableLambda 994310481 qahSing994Sig id)), st.jvmHeap, hp')
      | _, _, _ => none)
    (invokeComposableLambda := fun target caps _ jh hp =>
      let ns := runChild target caps
      let hp' :=
        match hp.frameStack with
        | f :: rest => { hp with frameStack := { f with children := f.children ++ ns } :: rest }
        | [] => { hp with rootNodes := hp.rootNodes ++ ns }
      some (jh, hp'))

/-- Base (non-recursive) hooks for leaf lambdas (`lambda$0$1$0`, `lambda$0$2$0`, `lambda$1`, and leaf singletons). -/
def qahBaseHooks : Jvm.JvmHooks QahExt QahHeap :=
  qahHooks (fun _ _ => [])

/-- Real lifted execution of the innermost lambdas (`lambda$0$1$0`, `lambda$0$2$0`, and singleton leaves `1125326365`, `994310481`). -/
def qahExecLeaf (target : String) (caps : List QahVal) : List UiNode :=
  if target == qahSing1125Sig then
    match Jvm.runJvmRes qahBaseHooks 100 ComposableSingletons_QuickAccessSettingHeaderKt_lambda_1125326365_lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)]) with
    | some (_, endSt) => endSt.heap.rootNodes
    | none => []
  else if target == qahSing994Sig then
    match Jvm.runJvmRes qahBaseHooks 100 ComposableSingletons_QuickAccessSettingHeaderKt_lambda_994310481_lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)]) with
    | some (_, endSt) => endSt.heap.rootNodes
    | none => []
  else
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

/-- Real lifted execution of the mid-level lambdas (`lambda$0$0`, `lambda$0$1`, `lambda$0$2`, and singleton tooltip `-768061621`). -/
def qahExecMid (target : String) (caps : List QahVal) : List UiNode :=
  if target == qahSingNeg768Sig then
    match Jvm.runJvmRes (qahHooks qahExecLeaf) 120
        ComposableSingletons_QuickAccessSettingHeaderKt_lambda__768061621_lambda_0_prog
        (initComposeState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]) with
    | some (_, endSt) => endSt.heap.rootNodes
    | none => []
  else if target == qahLam00Sig then
    match caps with
    | [openCb] =>
      match Jvm.runJvmRes (qahHooks qahExecLeaf) 100 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_0_prog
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

theorem qah_sing1125_equiv :
    ∃ endSt,
      Jvm.runJvmRes qahBaseHooks 100 ComposableSingletons_QuickAccessSettingHeaderKt_lambda_1125326365_lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "OpenInSettings" []] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem qah_sing994_equiv :
    ∃ endSt,
      Jvm.runJvmRes qahBaseHooks 100 ComposableSingletons_QuickAccessSettingHeaderKt_lambda_994310481_lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.icon "Icons.Filled.OpenInFull" (some "OpenInSettings") []] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem qah_singNeg768_outer (runLeaf : String → List QahVal → List UiNode) :
    ∃ endSt,
      Jvm.runJvmRes (qahHooks runLeaf) 120
        ComposableSingletons_QuickAccessSettingHeaderKt_lambda__768061621_lambda_0_prog
        (initComposeState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.plainTooltip [] (runLeaf qahSing1125Sig [])] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem qah_lam010_equiv (isFavorite : Bool) :
    ∃ endSt,
      Jvm.runJvmRes qahBaseHooks 100 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_1_0_prog
        (initComposeState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext .composer), (2, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text (if isFavorite then "RemoveSettingFromQuickAccess" else "AddSettingToQuickAccess") []] := by
  cases isFavorite <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem qah_lam020_equiv (isFavorite : Bool) :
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

theorem qah_lam00_outer (runLeaf : String → List QahVal → List UiNode) :
    ∃ endSt,
      Jvm.runJvmRes (qahHooks runLeaf) 100 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_0_prog
        (initComposeState [(0, .ext (.lambda "onOpenInSettings" 0)), (1, .ext .composer), (2, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.iconButton "onOpenInSettings" [] (runLeaf qahSing994Sig [])] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem qah_lam01_outer (runLeaf : String → List QahVal → List UiNode) (isFavorite : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (qahHooks runLeaf) 120 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_1_prog
        (initComposeState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.plainTooltip [] (runLeaf qahLam010Sig [.i32 (if isFavorite then 1 else 0)])] := by
  cases isFavorite <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem qah_lam02_outer (runLeaf : String → List QahVal → List UiNode) (isFavorite : Bool) :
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
        [.tooltipBox (runMid qahSingNeg768Sig []) [] (runMid qahLam00Sig [.ext (.lambda "onOpenInSettings" 0)]),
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

private theorem qahExecLeaf_sing1125 : qahExecLeaf qahSing1125Sig [] = [.text "OpenInSettings" []] := by
  have ⟨_, hr, hn⟩ := qah_sing1125_equiv
  unfold qahExecLeaf
  simp only [beq_self_eq_true, ↓reduceIte, hr, hn]

private theorem qahExecLeaf_sing994 :
    qahExecLeaf qahSing994Sig [] = [.icon "Icons.Filled.OpenInFull" (some "OpenInSettings") []] := by
  have ⟨_, hr, hn⟩ := qah_sing994_equiv
  have hne : (qahSing994Sig == qahSing1125Sig) = false := rfl
  unfold qahExecLeaf
  simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hr, hn]

private theorem qahExecLeaf_010 (isFavorite : Bool) :
    qahExecLeaf qahLam010Sig [.i32 (if isFavorite then 1 else 0)] =
      [.text (if isFavorite then "RemoveSettingFromQuickAccess" else "AddSettingToQuickAccess") []] := by
  have ⟨_, hr, hn⟩ := qah_lam010_equiv isFavorite
  have hne1 : (qahLam010Sig == qahSing1125Sig) = false := rfl
  have hne2 : (qahLam010Sig == qahSing994Sig) = false := rfl
  unfold qahExecLeaf
  simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hr, hn]

private theorem qahExecLeaf_020 (isFavorite : Bool) :
    qahExecLeaf qahLam020Sig [.i32 (if isFavorite then 1 else 0)] =
      [if isFavorite then
        .icon "Icons.Filled.Bookmark" (some "RemoveSettingFromQuickAccess") []
       else
        .icon "Icons.Outlined.BookmarkBorder" (some "AddSettingToQuickAccess") []] := by
  have ⟨_, hr, hn⟩ := qah_lam020_equiv isFavorite
  have hne1 : (qahLam020Sig == qahSing1125Sig) = false := rfl
  have hne2 : (qahLam020Sig == qahSing994Sig) = false := rfl
  have hne3 : (qahLam020Sig == qahLam010Sig) = false := rfl
  unfold qahExecLeaf
  simp only [hne1, hne2, hne3, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hr, hn]

private theorem qahExecMid_singNeg768 :
    qahExecMid qahSingNeg768Sig [] = [.plainTooltip [] [.text "OpenInSettings" []]] := by
  have ⟨_, hr, hn⟩ := qah_singNeg768_outer qahExecLeaf
  unfold qahExecMid
  simp only [beq_self_eq_true, ↓reduceIte, hr, hn, qahExecLeaf_sing1125]

private theorem qahExecMid_00 :
    qahExecMid qahLam00Sig [.ext (.lambda "onOpenInSettings" 0)] =
      [.iconButton "onOpenInSettings" [] [.icon "Icons.Filled.OpenInFull" (some "OpenInSettings") []]] := by
  have ⟨_, hr, hn⟩ := qah_lam00_outer qahExecLeaf
  have hne : (qahLam00Sig == qahSingNeg768Sig) = false := rfl
  unfold qahExecMid
  simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hr, hn, qahExecLeaf_sing994]

private theorem qahExecMid_01 (isFavorite : Bool) :
    qahExecMid qahLam01Sig [.i32 (if isFavorite then 1 else 0)] =
      [.plainTooltip [] [.text (if isFavorite then "RemoveSettingFromQuickAccess" else "AddSettingToQuickAccess") []]] := by
  have ⟨_, hr, hn⟩ := qah_lam01_outer qahExecLeaf isFavorite
  have hne1 : (qahLam01Sig == qahSingNeg768Sig) = false := rfl
  have hne2 : (qahLam01Sig == qahLam00Sig) = false := rfl
  unfold qahExecMid
  simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hr, hn, qahExecLeaf_010]

private theorem qahExecMid_02 (isFavorite : Bool) :
    qahExecMid qahLam02Sig [.i32 (if isFavorite then 1 else 0), .ext (.lambda "setIsFavorite" 0)] =
      [.iconToggleButton isFavorite "setIsFavorite" []
        [if isFavorite then
          .icon "Icons.Filled.Bookmark" (some "RemoveSettingFromQuickAccess") []
         else
          .icon "Icons.Outlined.BookmarkBorder" (some "AddSettingToQuickAccess") []]] := by
  have ⟨_, hr, hn⟩ := qah_lam02_outer qahExecLeaf isFavorite
  have hne1 : (qahLam02Sig == qahSingNeg768Sig) = false := rfl
  have hne2 : (qahLam02Sig == qahLam00Sig) = false := rfl
  have hne3 : (qahLam02Sig == qahLam01Sig) = false := rfl
  unfold qahExecMid
  simp only [hne1, hne2, hne3, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hr, hn, qahExecLeaf_020]

/-- UI Theorem 1: End-to-end `QuickAccessSettingHeader` bytecode composes all lifted child and singleton lambdas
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
  have ⟨endSt, hrun, htree⟩ := qah_outer_equiv qahExecMid isFavorite hasOpen
  refine ⟨endSt, hrun, ?_⟩
  rw [htree, qahExecMid_01 isFavorite, qahExecMid_02 isFavorite]
  cases isFavorite <;> cases hasOpen <;>
    simp only [Bool.false_eq_true, ↓reduceIte, qahExecMid_singNeg768, qahExecMid_00,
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

private def qahInitState (isFavorite : Bool) (hp : QahHeap := { user := default })
    (jh : Jvm.JvmHeap QahExt := {}) : Jvm.JvmState QahExt QahHeap :=
  initComposeState
    [(0, .i32 (if isFavorite then 1 else 0)),
     (1, .ext (.lambda "setIsFavorite" 0)),
     (2, .ext (.modifier [])),
     (3, .null),
     (4, .ext .composer),
     (5, .i32 0),
     (6, .i32 0)]
    hp jh

private def qahRunTwoPassSkip (runMid : String → List QahVal → List UiNode) (isFavorite : Bool) :
    Option (QahVal × QahVal × Bool × List UiNode) :=
  match Jvm.runJvmResFast (qahHooks runMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog 0
      QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog (qahInitState isFavorite) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast (qahHooks runMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog 0
        QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (qahInitState isFavorite (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) =>
      some (r1, r2, st2.heap.skipped, st2.heap.rootNodes)

/-- UI Theorem 3: Slot-table recomposition skipping soundness — after initial composition populates the
    restart group's slot table, recomposing `QuickAccessSettingHeader` with unchanged inputs via
    `beginRecomposeHeap` hits matching slots, calls `skipToGroupEnd()`, and emits zero UI nodes. -/
theorem quickAccessSettingHeader_skipping_soundness (runMid : String → List QahVal → List UiNode) (isFavorite : Bool) :
    ∃ st1 st2,
      Jvm.runJvmRes (qahHooks runMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (qahInitState isFavorite) = some (.unit, st1) ∧
      Jvm.runJvmRes (qahHooks runMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (qahInitState isFavorite (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  have heval : qahRunTwoPassSkip runMid isFavorite = some (.unit, .unit, true, []) := by
    cases isFavorite <;> rfl
  unfold qahRunTwoPassSkip at heval
  cases h1 : Jvm.runJvmResFast (qahHooks runMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog 0
      QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog (qahInitState isFavorite) with
  | none => simp [h1] at heval
  | some p1 =>
    cases p1 with
    | mk r1 st1 =>
      simp only [h1] at heval
      cases h2 : Jvm.runJvmResFast (qahHooks runMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog 0
          QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
          (qahInitState isFavorite (beginRecomposeHeap st1.heap) st1.jvmHeap) with
      | none => simp [h2] at heval
      | some p2 =>
        cases p2 with
        | mk r2 st2 =>
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, hsk2, hn2⟩
          exact ⟨st1, st2,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h2, hsk2, hn2⟩

/-- UI Theorem 4: `updateScope` recomposition lambda (`lambda$1`) and `ComposableSingletons$QuickAccessSettingHeaderKt`
    `<init>`, `<clinit>`, and singleton getters. -/
theorem quickAccessSettingHeader_updateScope_lambda_equiv :
    (∃ endSt,
      Jvm.runJvmRes qahBaseHooks 30 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_1_prog
        (initComposeState
          [(0, .i32 1), (1, .ext (.lambda "setIsFavorite" 0)), (2, .ext (.modifier [])),
           (3, .null), (4, .i32 0), (5, .i32 0), (6, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) ∧
    Jvm.runJvm qahBaseHooks 10 ComposableSingletons_QuickAccessSettingHeaderKt_init_prog
      (initComposeState [(0, .ext (.user .singletonsObj))]) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes qahBaseHooks 60 ComposableSingletons_QuickAccessSettingHeaderKt_clinit_prog
        (initComposeState []) = some (.unit, endSt) ∧
      Jvm.runJvm qahBaseHooks 10
        ComposableSingletons_QuickAccessSettingHeaderKt_getLambda_1125326365_ComposeLife_ui_settings_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 1125326365 qahSing1125Sig 0)) ∧
      Jvm.runJvm qahBaseHooks 10
        ComposableSingletons_QuickAccessSettingHeaderKt_getLambda__768061621_ComposeLife_ui_settings_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 3526905675 qahSingNeg768Sig 1)) ∧
      Jvm.runJvm qahBaseHooks 10
        ComposableSingletons_QuickAccessSettingHeaderKt_getLambda_994310481_ComposeLife_ui_settings_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 994310481 qahSing994Sig 2))) :=
  ⟨⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl, rfl, rfl⟩⟩

end UiSettings.KotlinJvmVerification

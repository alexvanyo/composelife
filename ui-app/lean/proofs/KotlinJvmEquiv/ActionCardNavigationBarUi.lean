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
import models.ActionCardNavigationBarUiModel
import theorems.ActionCardNavigationBarUiModelTheorems

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open UiApp.ActionCardNavigationBarUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

/-- Domain extension for `ActionCardNavigationBarKt` Compose UI bytecode verification. -/
inductive NavBarUserExt where
  | actionCardState (tab : ActionCardTab)
  | inlineNavState (tab : ActionCardTab)
  | backstackEntry (tab : ActionCardTab)
  | tabDest (tab : ActionCardTab)
  | stringsSingleton
  | paramStr (key : String)
  | singletonsObj
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap for `ActionCardNavigationBarKt`. -/
structure NavBarUserHeap where
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev NavBarExt := ComposeExt NavBarUserExt
abbrev NavBarHeap := ComposeHeap NavBarUserExt NavBarUserHeap
abbrev NavBarVal := Jvm.JvmVal NavBarExt

private def navLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt.ActionCardNavigationBar$lambda$1:(Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState;Landroidx/compose/foundation/layout/RowScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def navLam11Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt.ActionCardNavigationBar$lambda$1$1:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def navLam13Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt.ActionCardNavigationBar$lambda$1$3:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def navLam15Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt.ActionCardNavigationBar$lambda$1$5:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def navLam2Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt.ActionCardNavigationBar$lambda$2:(Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState;ZLandroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def navSingSpeedSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt.lambda_1867934115$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def navSingEditSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt.lambda_1605994714$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def navSingSettingsSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt.lambda__476556645$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def navBarUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState", "getInlineNavigationState" => some 0
  | "com/alexvanyo/composelife/navigation/NavigationStateKt", "getCurrentEntry" => some 1
  | "com/alexvanyo/composelife/navigation/BackstackEntry", "getValue" => some 0
  | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt", "ActionCardNavigationBar$lambda$0" => some 1
  | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt", "ActionCardNavigationBar" => some 6
  | "com/alexvanyo/composelife/ui/util/WindowInsetsExtensionsKt", "getZero" => some 1
  | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt", "getSpeed" => some 1
  | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt", "getEdit" => some 1
  | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt", "getSettings" => some 1
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt", "parameterizedStringResource" => some 3
  | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt", "<init>" => some 0
  | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt",
      "getLambda$1867934115$ComposeLife_ui_app" => some 0
  | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt",
      "getLambda$1605994714$ComposeLife_ui_app" => some 0
  | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt",
      "getLambda$-476556645$ComposeLife_ui_app" => some 0
  | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$1$1", "<init>" => some 1
  | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$3$1", "<init>" => some 1
  | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$5$1", "<init>" => some 1
  | "LambdaMetafactory", m =>
    if m == navSingSpeedSig || m == navSingEditSig || m == navSingSettingsSig then some 0
    else if m == navLam1Sig || m == navLam11Sig || m == navLam13Sig || m == navLam15Sig then some 1
    else if m == navLam2Sig then some 5
    else none
  | _, _ => none

/-- Compositional hooks for `ActionCardNavigationBarKt` and `ComposableSingletons$ActionCardNavigationBarKt`:
    `runChild` executes a child composable lambda `(target, captures)` and returns its emitted `List UiNode`. -/
def navBarHooks (runChild : String → List NavBarVal → List UiNode) : Jvm.JvmHooks NavBarExt NavBarHeap :=
  mkComposeHooks
    (isSubtypeOf := fun a b =>
      a == b || b == "java/lang/Object" ||
      (b == "kotlin/jvm/functions/Function0" &&
        (a == "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$1$1" ||
         a == "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$3$1" ||
         a == "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$5$1")))
    (userCheckCast := fun cls u =>
      match u, cls with
      | .backstackEntry _, "com/alexvanyo/composelife/navigation/BackstackEntry" => some (.ext (.user u))
      | _, _ => none)
    (userArity := navBarUserArity)
    (userInstanceOf := fun u cls =>
      match u, cls with
      | .tabDest .speed, "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed" => true
      | .tabDest .edit, "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit" => true
      | .tabDest .settings, "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings" => true
      | _, _ => false)
    (userGetStatic := fun st cls field _ =>
      match st.jvmHeap.getStatic? cls field with
      | some v => some v
      | none =>
        match cls, field with
        | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt", "INSTANCE" =>
          some (.ext (.user .singletonsObj))
        | "com/alexvanyo/composelife/ui/app/resources/Strings", "INSTANCE" =>
          some (.ext (.user .stringsSingleton))
        | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable" =>
          some (.i32 0)
        | _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState", "getInlineNavigationState",
          [.ext (.user (.actionCardState tab))] =>
        some (some (.ext (.user (.inlineNavState tab))), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/navigation/BackstackEntry", "getValue",
          [.ext (.user (.backstackEntry tab))] =>
        some (some (.ext (.user (.tabDest tab))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt",
          "getLambda$1867934115$ComposeLife_ui_app", _ =>
        let (id, hp') := allocLambda st.heap navSingSpeedSig []
        some (some (.ext (.composableLambda 1867934115 navSingSpeedSig id)), st.jvmHeap, hp')
      | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt",
          "getLambda$1605994714$ComposeLife_ui_app", _ =>
        let (id, hp') := allocLambda st.heap navSingEditSig []
        some (some (.ext (.composableLambda 1605994714 navSingEditSig id)), st.jvmHeap, hp')
      | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt",
          "getLambda$-476556645$ComposeLife_ui_app", _ =>
        let (id, hp') := allocLambda st.heap navSingSettingsSig []
        some (some (.ext (.composableLambda 3818410651 navSingSettingsSig id)), st.jvmHeap, hp')
      | _, _, _ => none)
    (userInvokeSpecial := fun st cls method _ _ =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt", "<init>" =>
        some (none, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$1$1", "<init>" =>
        some (none, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$3$1", "<init>" =>
        some (none, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$5$1", "<init>" =>
        some (none, st.jvmHeap, st.heap)
      | _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/navigation/NavigationStateKt", "getCurrentEntry",
          [.ext (.user (.inlineNavState tab))] =>
        some (some (.ext (.user (.backstackEntry tab))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/util/WindowInsetsExtensionsKt", "getZero", _ =>
        some (some (.ext (.windowInsets "Zero")), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt", "getSpeed", _ =>
        some (some (.ext (.user (.paramStr "Speed"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt", "getEdit", _ =>
        some (some (.ext (.user (.paramStr "Edit"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt", "getSettings", _ =>
        some (some (.ext (.user (.paramStr "Settings"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
          "parameterizedStringResource", [.ext (.user (.paramStr k)), _, _] =>
        some (some (.str k), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt", "ActionCardNavigationBar$lambda$0",
          [.ext (.stateVal c)] =>
        some (some (.i64 c), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt", "ActionCardNavigationBar", _ =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | _, _, _ => none)
    (invokeComposableLambda := fun target caps _ jh hp =>
      let ns := runChild target caps
      let hp' :=
        match hp.frameStack with
        | f :: rest => { hp with frameStack := { f with children := f.children ++ ns } :: rest }
        | [] => { hp with rootNodes := hp.rootNodes ++ ns }
      some (jh, hp'))

/-- Base (non-recursive) hooks for icon lambdas, singleton label lambdas, `lambda$0`, and `lambda$2`. -/
def navBarBaseHooks : Jvm.JvmHooks NavBarExt NavBarHeap :=
  navBarHooks (fun _ _ => [])

/-- Real lifted execution of the 3 tab icon lambdas (`lambda$1$1`, `lambda$1$3`, `lambda$1$5`)
    and the 3 `ComposableSingletons` tab label lambdas (`Speed`, `Edit`, `Settings`). -/
def navBarExecIcon (target : String) (caps : List NavBarVal) : List UiNode :=
  if target == navSingSpeedSig then
    match Jvm.runJvmRes navBarBaseHooks 100 ComposableSingletons_ActionCardNavigationBarKt_lambda_1867934115_lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)]) with
    | some (_, endSt) => endSt.heap.rootNodes
    | none => []
  else if target == navSingEditSig then
    match Jvm.runJvmRes navBarBaseHooks 100 ComposableSingletons_ActionCardNavigationBarKt_lambda_1605994714_lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)]) with
    | some (_, endSt) => endSt.heap.rootNodes
    | none => []
  else if target == navSingSettingsSig then
    match Jvm.runJvmRes navBarBaseHooks 100 ComposableSingletons_ActionCardNavigationBarKt_lambda__476556645_lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)]) with
    | some (_, endSt) => endSt.heap.rootNodes
    | none => []
  else
    match caps with
    | [selVal] =>
      if target == navLam11Sig then
        match Jvm.runJvmRes navBarBaseHooks 80 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_1_prog
            (initComposeState [(0, selVal), (1, .ext .composer), (2, .i32 0)]) with
        | some (_, endSt) => endSt.heap.rootNodes
        | none => []
      else if target == navLam13Sig then
        match Jvm.runJvmRes navBarBaseHooks 80 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_3_prog
            (initComposeState [(0, selVal), (1, .ext .composer), (2, .i32 0)]) with
        | some (_, endSt) => endSt.heap.rootNodes
        | none => []
      else if target == navLam15Sig then
        match Jvm.runJvmRes navBarBaseHooks 80 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_5_prog
            (initComposeState [(0, selVal), (1, .ext .composer), (2, .i32 0)]) with
        | some (_, endSt) => endSt.heap.rootNodes
        | none => []
      else []
    | _ => []

/-- Real lifted execution of the `NavigationBar` content lambda (`lambda$1`). -/
def navBarExecBody (target : String) (caps : List NavBarVal) : List UiNode :=
  if target == navLam1Sig then
    match caps with
    | [stateVal] =>
      match Jvm.runJvmRes (navBarHooks navBarExecIcon) 350 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_prog
          (initComposeState [(0, stateVal), (1, .ext .rowScope), (2, .ext .composer), (3, .i32 0)]) with
      | some (_, endSt) => endSt.heap.rootNodes
      | none => []
    | _ => []
  else []

theorem navBar_singSpeed_equiv :
    ∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 100 ComposableSingletons_ActionCardNavigationBarKt_lambda_1867934115_lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "Speed" []] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem navBar_singEdit_equiv :
    ∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 100 ComposableSingletons_ActionCardNavigationBarKt_lambda_1605994714_lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "Edit" []] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem navBar_singSettings_equiv :
    ∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 100 ComposableSingletons_ActionCardNavigationBarKt_lambda__476556645_lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "Settings" []] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem navBar_lam11_equiv (sel : Bool) :
    ∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 80 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_1_prog
        (initComposeState [(0, .i32 (if sel then 1 else 0)), (1, .ext .composer), (2, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.icon (if sel then "Icons.Filled.Speed" else "Icons.Outlined.Speed") (some "") []] := by
  cases sel <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem navBar_lam13_equiv (sel : Bool) :
    ∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 80 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_3_prog
        (initComposeState [(0, .i32 (if sel then 1 else 0)), (1, .ext .composer), (2, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.icon (if sel then "Icons.Filled.Edit" else "Icons.Outlined.Edit") (some "") []] := by
  cases sel <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem navBar_lam15_equiv (sel : Bool) :
    ∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 80 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_5_prog
        (initComposeState [(0, .i32 (if sel then 1 else 0)), (1, .ext .composer), (2, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.icon (if sel then "Icons.Filled.Settings" else "Icons.Outlined.Settings") (some "") []] := by
  cases sel <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem navBar_lam1_outer (runIcon : String → List NavBarVal → List UiNode) (tab : ActionCardTab) :
    let speedSel := tab == .speed
    let editSel := tab == .edit
    let settingsSel := tab == .settings
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks runIcon) 350 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_prog
        (initComposeState [(0, .ext (.user (.actionCardState tab))), (1, .ext .rowScope), (2, .ext .composer), (3, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [ .navigationBarItem speedSel
            "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$1$1"
            (runIcon navLam11Sig [.i32 (if speedSel then 1 else 0)])
            (runIcon navSingSpeedSig []) [],
          .navigationBarItem editSel
            "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$3$1"
            (runIcon navLam13Sig [.i32 (if editSel then 1 else 0)])
            (runIcon navSingEditSig []) [],
          .navigationBarItem settingsSel
            "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$5$1"
            (runIcon navLam15Sig [.i32 (if settingsSel then 1 else 0)])
            (runIcon navSingSettingsSig []) [] ] := by
  cases tab <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

private theorem navBar_outer_equiv (runBody : String → List NavBarVal → List UiNode)
    (tab : ActionCardTab) (isElevated : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks runBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState tab))), (1, .i32 (if isElevated then 1 else 0)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.navigationBar (if isElevated then 0xFF202020 else 0xFF101010) []
          (runBody navLam1Sig [.ext (.user (.actionCardState tab))])] := by
  cases tab <;> cases isElevated <;> exact runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

private theorem navBarExecIcon_singSpeed : navBarExecIcon navSingSpeedSig [] = [.text "Speed" []] := by
  have ⟨_, hr, hn⟩ := navBar_singSpeed_equiv
  unfold navBarExecIcon
  simp only [beq_self_eq_true, ↓reduceIte, hr, hn]

private theorem navBarExecIcon_singEdit : navBarExecIcon navSingEditSig [] = [.text "Edit" []] := by
  have ⟨_, hr, hn⟩ := navBar_singEdit_equiv
  have hne : (navSingEditSig == navSingSpeedSig) = false := rfl
  unfold navBarExecIcon
  simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hr, hn]

private theorem navBarExecIcon_singSettings : navBarExecIcon navSingSettingsSig [] = [.text "Settings" []] := by
  have ⟨_, hr, hn⟩ := navBar_singSettings_equiv
  have hne1 : (navSingSettingsSig == navSingSpeedSig) = false := rfl
  have hne2 : (navSingSettingsSig == navSingEditSig) = false := rfl
  unfold navBarExecIcon
  simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hr, hn]

private theorem navBarExecIcon_11 (sel : Bool) :
    navBarExecIcon navLam11Sig [.i32 (if sel then 1 else 0)] =
      [.icon (if sel then "Icons.Filled.Speed" else "Icons.Outlined.Speed") (some "") []] := by
  have ⟨s, hr, hn⟩ := navBar_lam11_equiv sel
  have hne1 : (navLam11Sig == navSingSpeedSig) = false := rfl
  have hne2 : (navLam11Sig == navSingEditSig) = false := rfl
  have hne3 : (navLam11Sig == navSingSettingsSig) = false := rfl
  unfold navBarExecIcon
  simp only [hne1, hne2, hne3, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hr, hn]

private theorem navBarExecIcon_13 (sel : Bool) :
    navBarExecIcon navLam13Sig [.i32 (if sel then 1 else 0)] =
      [.icon (if sel then "Icons.Filled.Edit" else "Icons.Outlined.Edit") (some "") []] := by
  have ⟨s, hr, hn⟩ := navBar_lam13_equiv sel
  have hne1 : (navLam13Sig == navSingSpeedSig) = false := rfl
  have hne2 : (navLam13Sig == navSingEditSig) = false := rfl
  have hne3 : (navLam13Sig == navSingSettingsSig) = false := rfl
  have hne4 : (navLam13Sig == navLam11Sig) = false := rfl
  unfold navBarExecIcon
  simp only [hne1, hne2, hne3, hne4, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hr, hn]

private theorem navBarExecIcon_15 (sel : Bool) :
    navBarExecIcon navLam15Sig [.i32 (if sel then 1 else 0)] =
      [.icon (if sel then "Icons.Filled.Settings" else "Icons.Outlined.Settings") (some "") []] := by
  have ⟨s, hr, hn⟩ := navBar_lam15_equiv sel
  have hne1 : (navLam15Sig == navSingSpeedSig) = false := rfl
  have hne2 : (navLam15Sig == navSingEditSig) = false := rfl
  have hne3 : (navLam15Sig == navSingSettingsSig) = false := rfl
  have hne4 : (navLam15Sig == navLam11Sig) = false := rfl
  have hne5 : (navLam15Sig == navLam13Sig) = false := rfl
  unfold navBarExecIcon
  simp only [hne1, hne2, hne3, hne4, hne5, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hr, hn]

private theorem navBarExecBody_eq (tab : ActionCardTab) :
    navBarExecBody navLam1Sig [.ext (.user (.actionCardState tab))] =
      [ .navigationBarItem (tab == .speed)
          "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$1$1"
          [.icon (if (tab == .speed) then "Icons.Filled.Speed" else "Icons.Outlined.Speed") (some "") []]
          [.text "Speed" []] [],
        .navigationBarItem (tab == .edit)
          "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$3$1"
          [.icon (if (tab == .edit) then "Icons.Filled.Edit" else "Icons.Outlined.Edit") (some "") []]
          [.text "Edit" []] [],
        .navigationBarItem (tab == .settings)
          "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$5$1"
          [.icon (if (tab == .settings) then "Icons.Filled.Settings" else "Icons.Outlined.Settings") (some "") []]
          [.text "Settings" []] [] ] := by
  have ⟨s, hr, hn⟩ := navBar_lam1_outer navBarExecIcon tab
  unfold navBarExecBody
  simp only [beq_self_eq_true, ↓reduceIte, hr, hn,
    navBarExecIcon_singSpeed, navBarExecIcon_singEdit, navBarExecIcon_singSettings,
    navBarExecIcon_11, navBarExecIcon_13, navBarExecIcon_15]

/-- UI Theorem 1: End-to-end `ActionCardNavigationBar` bytecode composes all lifted child and singleton lambdas
    and emits the exact `actionCardNavBarUi` tree for every `(tab, isElevated)`. -/
theorem actionCardNavBar_ui_tree_equiv (tab : ActionCardTab) (isElevated : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState tab))), (1, .i32 (if isElevated then 1 else 0)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = actionCardNavBarUi tab isElevated := by
  have ⟨endSt, hrun, htree⟩ := navBar_outer_equiv navBarExecBody tab isElevated
  refine ⟨endSt, hrun, ?_⟩
  rw [htree, navBarExecBody_eq]
  rfl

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

/-- UI Theorem 3: `State` delegate (`lambda$0`), `updateScope` (`lambda$2`), and
    `ComposableSingletons$ActionCardNavigationBarKt` `<init>`, `<clinit>`, and getters. -/
theorem actionCardNavBar_helpers_equiv (c : UInt64) :
    Jvm.runJvm navBarBaseHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_0_prog
      (initComposeState [(0, .ext (.stateVal c))]) = some (.i64 c) ∧
    (∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_2_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState .speed))), (1, .i32 1), (2, .ext (.modifier [])),
           (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) ∧
    Jvm.runJvm navBarBaseHooks 10 ComposableSingletons_ActionCardNavigationBarKt_init_prog
      (initComposeState [(0, .ext (.user .singletonsObj))]) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 60 ComposableSingletons_ActionCardNavigationBarKt_clinit_prog
        (initComposeState []) = some (.unit, endSt) ∧
      Jvm.runJvm navBarBaseHooks 10
        ComposableSingletons_ActionCardNavigationBarKt_getLambda_1867934115_ComposeLife_ui_app_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 1867934115 navSingSpeedSig 0)) ∧
      Jvm.runJvm navBarBaseHooks 10
        ComposableSingletons_ActionCardNavigationBarKt_getLambda_1605994714_ComposeLife_ui_app_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 1605994714 navSingEditSig 1)) ∧
      Jvm.runJvm navBarBaseHooks 10
        ComposableSingletons_ActionCardNavigationBarKt_getLambda__476556645_ComposeLife_ui_app_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 3818410651 navSingSettingsSig 2))) :=
  ⟨rfl, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl, rfl, rfl⟩⟩

end UiApp.KotlinJvmVerification

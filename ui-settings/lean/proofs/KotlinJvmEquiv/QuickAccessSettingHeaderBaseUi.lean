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

def qahLam00Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt.QuickAccessSettingHeader$lambda$0$0:(Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def qahLam01Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt.QuickAccessSettingHeader$lambda$0$1:(ZLandroidx/compose/material3/TooltipScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def qahLam010Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt.QuickAccessSettingHeader$lambda$0$1$0:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def qahLam02Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt.QuickAccessSettingHeader$lambda$0$2:(ZLkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def qahLam020Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt.QuickAccessSettingHeader$lambda$0$2$0:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def qahSing1125Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt._get_lambda_1125326365_$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def qahSingNeg768Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt._get_lambda__768061621_$lambda$0:(Landroidx/compose/material3/TooltipScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def qahSing994Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt._get_lambda_994310481_$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Active composer heap for standalone composable lambda execution inside a parent group. -/
def qahLambdaInitHeap : QahHeap :=
  { composer := Compose.startRestartGroup {} 0,
    lambdas := [(0, (qahSing1125Sig, []))],
    nextLambdaId := 1,
    user := () }

private def qashDescArity (cls method desc : String) : Option Nat :=
  match method with
  | "<init>" | "endNode" | "endReplaceGroup" | "endRestartGroup" | "getAbove-lOKsHw4" | "getApplier" | "getApplyOnDeactivatedNodeAssertion" | "getCenterVertically" | "getConstructor" | "getCurrentCompositionLocalMap" | "getDefault" | "getInserting" | "getLambda$-768061621$ComposeLife_ui_settings" | "getLambda$1125326365$ComposeLife_ui_settings" | "getLambda$994310481$ComposeLife_ui_settings" | "getOutline-0d7_KjU" | "getSetCompositeKeyHash" | "getSetMeasurePolicy" | "getSetModifier" | "getSetResolvedCompositionLocals" | "getStart" | "invalidApplier" | "isTraceInProgress" | "skipToGroupEnd" | "startReusableNode" | "traceEventEnd" | "useNode" => some 0
  | "changed" | "changedInstance" | "constructor-impl" | "createNode" | "getAddSettingToQuickAccess" | "getBookmark" | "getBookmarkBorder" | "getOpenInFull" | "getOpenInSettings" | "getRemoveSettingFromQuickAccess" | "hashCode" | "sourceInformationMarkerEnd" | "startReplaceGroup" | "startRestartGroup" | "updateChangedFlags" | "updateScope" | "valueOf" => some 1
  | "checkNotNullParameter" | "getColorScheme" | "getCurrentCompositeKeyHashCode" | "materializeModifier" | "reconcile-impl" | "shouldExecute" | "sourceInformation" | "width-3ABfNKs" => some 2
  | "composableLambdaInstance" | "parameterizedStringResource" | "set-impl" | "sourceInformationMarkerStart" => some 3
  | "fillMaxWidth$default" | "rowMeasurePolicy" | "traceEventStart" => some 4
  | "rememberComposableLambda" | "rememberTooltipPositionProvider-Hu5FAss" => some 5
  | "HorizontalDivider-9IZ8Weo" | "rememberTooltipState" | "weight$default" => some 6
  | "Icon-ww6aTOc" | "QuickAccessSettingHeader" | "copy-wmQWz5c$default" => some 7
  | "IconButton" => some 10
  | "IconToggleButton" => some 11
  | "TooltipBox" => some 12
  | "PlainTooltip-gv3ox5I" => some 13
  | "Text-Nvy7gAk" => some 22
  | "LambdaMetafactory" =>
    if cls == "<invokedynamic-packed>" then
      match desc with
      | "()Lkotlin/jvm/functions/Function2;" => some 2
      | "()Lkotlin/jvm/functions/Function3;" => some 3
      | "(Lkotlin/jvm/functions/Function0;)Lkotlin/jvm/functions/Function2;" => some 18
      | "(Z)Lkotlin/jvm/functions/Function2;" => some 18
      | "(Z)Lkotlin/jvm/functions/Function3;" => some 19
      | "(ZLkotlin/jvm/functions/Function1;)Lkotlin/jvm/functions/Function2;" => some 34
      | "(ZLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function0;II)Lkotlin/jvm/functions/Function2;" => some 98
      | _ => none
    else none
  | _ => none

/-- Compositional hooks for `QuickAccessSettingHeaderKt` and `ComposableSingletons$QuickAccessSettingHeaderKt`:
    `runChild` executes a child composable lambda `(target, captures, jh, hp)`, threading `(jh, hp)`
    and failing closed (`none`) on child failure; `recordRecompose` captures exact arguments. -/
def qahHooks
    (runChild : String → List QahVal → Jvm.JvmHeap QahExt → QahHeap →
      Option (List UiNode × Jvm.JvmHeap QahExt × QahHeap)) :
    Jvm.JvmHooks QahExt QahHeap :=
  mkComposeHooks
    (userEqualsModeled := fun
      | .stringsSingleton | .singletonsObj | .paramStr _ => true)
    (userRefEq? := fun a b =>
      match a, b with
      | .stringsSingleton, .stringsSingleton => some true
      | .singletonsObj, .singletonsObj => some true
      | .stringsSingleton, .singletonsObj | .singletonsObj, .stringsSingleton => some false
      | _, _ => none)
    (descArity := qashDescArity)
    (userGetStatic := fun st cls field _ =>
      match st.jvmHeap.getStatic? cls field with
      | some v => some v
      | none =>
        match cls, field with
        | "com/alexvanyo/composelife/ui/settings/resources/Strings", "INSTANCE" =>
          some (.ext (.user .stringsSingleton))
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt", "INSTANCE" =>
          some (.ext (.user .singletonsObj))
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt", "lambda$1125326365"
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt", "lambda$-768061621"
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt", "lambda$994310481" =>
          some .null
        | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable" =>
          some (.i32 0)
        | _, _ => none)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt", "<init>", [recv] =>
        if recv.isRef && !recv.isNull then some (none, st.jvmHeap, st.heap) else none
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getAddSettingToQuickAccess",
          [.ext (.user .stringsSingleton)] =>
        some (some (.ext (.user (.paramStr "AddSettingToQuickAccess"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getRemoveSettingFromQuickAccess",
          [.ext (.user .stringsSingleton)] =>
        some (some (.ext (.user (.paramStr "RemoveSettingFromQuickAccess"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getOpenInSettings",
          [.ext (.user .stringsSingleton)] =>
        some (some (.ext (.user (.paramStr "OpenInSettings"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
          "parameterizedStringResource", [.ext (.user (.paramStr k)), _, _] =>
        some (some (.str k), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt", "QuickAccessSettingHeader", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt",
          "getLambda$1125326365$ComposeLife_ui_settings", [.ext (.user .singletonsObj)] =>
        match st.jvmHeap.getStatic?
            "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt"
            "lambda$1125326365" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none =>
          match allocLambda st.heap qahSing1125Sig [] with
          | (id, hp') =>
            let v : QahVal := .ext (.composableLambda 1125326365 qahSing1125Sig id)
            let jh' := st.jvmHeap.setStatic
              "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt"
              "lambda$1125326365" v
            some (some v, jh', hp')
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt",
          "getLambda$-768061621$ComposeLife_ui_settings", [.ext (.user .singletonsObj)] =>
        match allocLambda st.heap qahSingNeg768Sig [] with
        | (id, hp1) =>
          let (jh', hp') :=
            match st.jvmHeap.getStatic?
                "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt"
                "lambda$1125326365" with
            | some _ => (st.jvmHeap, hp1)
            | none =>
              match allocLambda hp1 qahSing1125Sig [] with
              | (id1, hp2) =>
                (st.jvmHeap.setStatic
                  "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt"
                  "lambda$1125326365"
                  (.ext (.composableLambda 1125326365 qahSing1125Sig id1)),
                 hp2)
          some (some (.ext (.composableLambda 3526905675 qahSingNeg768Sig id 3)), jh', hp')
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt",
          "getLambda$994310481$ComposeLife_ui_settings", [.ext (.user .singletonsObj)] =>
        match allocLambda st.heap qahSing994Sig [] with
        | (id, hp') => some (some (.ext (.composableLambda 994310481 qahSing994Sig id)), st.jvmHeap, hp')
      | _, _, _ => none)
    (invokeComposableLambda := fun target caps _ jh hp =>
      match runChild target caps jh hp with
      | some (ns, jh', hp1) =>
        let hp2 :=
          match hp1.frameStack with
          | f :: rest => { hp1 with frameStack := { f with children := f.children ++ ns } :: rest }
          | [] => { hp1 with rootNodes := hp1.rootNodes ++ ns }
        some (jh', hp2)
      | none => none)

/-- Base (non-recursive) hooks for leaf lambdas (`lambda$0$1$0`, `lambda$0$2$0`, `lambda$1`, and leaf singletons). -/
def qahBaseHooks : Jvm.JvmHooks QahExt QahHeap :=
  qahHooks (fun _ _ _ _ => none)

def qahThreadChild (hooks : Jvm.JvmHooks QahExt QahHeap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (slots : List (Nat × QahVal)) (jh : Jvm.JvmHeap QahExt) (hp : QahHeap) :
    Option (List UiNode × Jvm.JvmHeap QahExt × QahHeap) :=
  match hp with
  | ⟨comp, fs, rn, lams, nlam, nis, sk, usl, rc, ra, cd, ts, u⟩ =>
    let innerHp : QahHeap := ⟨comp, [], [], lams, nlam, nis, sk, usl, rc, ra, cd, ts, u⟩
    match Jvm.runJvmResFast hooks fuel prog 0 prog (initComposeState slots innerHp jh) with
    | some (_, ⟨_, _, _, endJh, ⟨endComp, _, endRn, endLams, endNlam, endNis, _, _, _, _, _, _, _⟩⟩) =>
      let hp' : QahHeap := ⟨endComp, fs, rn, endLams, endNlam, endNis, sk, usl, rc, ra, cd, ts, u⟩
      some (endRn, endJh, hp')
    | none => none

/-- Real lifted execution of the innermost lambdas (`lambda$0$1$0`, `lambda$0$2$0`, and singleton leaves `1125326365`, `994310481`),
    threading `(jh, hp)` and failing closed (`none`) on unknown target or execution failure. -/
def qahExecLeaf (target : String) (caps : List QahVal) (jh : Jvm.JvmHeap QahExt) (hp : QahHeap) :
    Option (List UiNode × Jvm.JvmHeap QahExt × QahHeap) :=
  match caps with
  | [] =>
    if target == qahSing1125Sig then
      qahThreadChild qahBaseHooks 100
        ComposableSingletons_QuickAccessSettingHeaderKt__get_lambda_1125326365__lambda_0_prog
        [(0, .ext .composer), (1, .i32 0)] jh hp
    else if target == qahSing994Sig then
      qahThreadChild qahBaseHooks 100
        ComposableSingletons_QuickAccessSettingHeaderKt__get_lambda_994310481__lambda_0_prog
        [(0, .ext .composer), (1, .i32 0)] jh hp
    else none
  | [isFavVal] =>
    if target == qahLam010Sig then
      qahThreadChild qahBaseHooks 100
        QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_1_0_prog
        [(0, isFavVal), (1, .ext .composer), (2, .i32 0)] jh hp
    else if target == qahLam020Sig then
      qahThreadChild qahBaseHooks 100
        QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_2_0_prog
        [(0, isFavVal), (1, .ext .composer), (2, .i32 0)] jh hp
    else none
  | _ => none

/-- Real lifted execution of the mid-level lambdas (`lambda$0$0`, `lambda$0$1`, `lambda$0$2`, and singleton tooltip `-768061621`),
    dispatching on capture shape before checking exact `target` to minimize kernel string comparisons. -/
def qahExecMid (target : String) (caps : List QahVal) (jh : Jvm.JvmHeap QahExt) (hp : QahHeap) :
    Option (List UiNode × Jvm.JvmHeap QahExt × QahHeap) :=
  match caps with
  | [] =>
    if target == qahSingNeg768Sig then
      qahThreadChild (qahHooks qahExecLeaf) 120
        ComposableSingletons_QuickAccessSettingHeaderKt__get_lambda__768061621__lambda_0_prog
        [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)] jh hp
    else none
  | [.i32 isFav] =>
    if target == qahLam01Sig then
      qahThreadChild (qahHooks qahExecLeaf) 120
        QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_1_prog
        [(0, .i32 isFav), (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 0)] jh hp
    else none
  | [openCb] =>
    if target == qahLam00Sig then
      qahThreadChild (qahHooks qahExecLeaf) 100
        QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_0_prog
        [(0, openCb), (1, .ext .composer), (2, .i32 0)] jh hp
    else none
  | [isFavVal, setFavCb] =>
    if target == qahLam02Sig then
      qahThreadChild (qahHooks qahExecLeaf) 120
        QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_2_prog
        [(0, isFavVal), (1, setFavCb), (2, .ext .composer), (3, .i32 0)] jh hp
    else none
  | _ => none

def qahInitState (isFavorite hasOpen : Bool) (hp : QahHeap := { user := default })
    (jh : Jvm.JvmHeap QahExt := {}) : Jvm.JvmState QahExt QahHeap :=
  let openArg : QahVal := if hasOpen then .ext (.lambda "onOpenInSettings" 0) else .null
  initComposeState
    [(0, .i32 (if isFavorite then 1 else 0)),
     (1, .ext (.lambda "setIsFavorite" 0)),
     (2, .ext (.modifier [])),
     (3, openArg),
     (4, .ext .composer),
     (5, .i32 0),
     (6, .i32 0)]
    hp jh

theorem qah_sing1125_equiv :
    ∃ endSt,
      Jvm.runJvmRes qahBaseHooks 100 ComposableSingletons_QuickAccessSettingHeaderKt__get_lambda_1125326365__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)] qahLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "OpenInSettings" []] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem qah_sing994_equiv :
    ∃ endSt,
      Jvm.runJvmRes qahBaseHooks 100 ComposableSingletons_QuickAccessSettingHeaderKt__get_lambda_994310481__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)] qahLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.icon "Icons.Filled.OpenInFull" (some "OpenInSettings") []] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem qah_singNeg768_equiv :
    ∃ endSt,
      Jvm.runJvmRes (qahHooks qahExecLeaf) 120
        ComposableSingletons_QuickAccessSettingHeaderKt__get_lambda__768061621__lambda_0_prog
        (initComposeState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)] qahLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.plainTooltip [] [.text "OpenInSettings" []]] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem qah_lam010_equiv (isFavorite : Bool) :
    ∃ endSt,
      Jvm.runJvmRes qahBaseHooks 100 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_1_0_prog
        (initComposeState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
          qahLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text (if isFavorite then "RemoveSettingFromQuickAccess" else "AddSettingToQuickAccess") []] := by
  cases isFavorite <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem qah_lam020_equiv (isFavorite : Bool) :
    ∃ endSt,
      Jvm.runJvmRes qahBaseHooks 100 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_2_0_prog
        (initComposeState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
          qahLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [if isFavorite then
          .icon "Icons.Filled.Bookmark" (some "RemoveSettingFromQuickAccess") []
         else
          .icon "Icons.Outlined.BookmarkBorder" (some "AddSettingToQuickAccess") []] := by
  cases isFavorite <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem qah_lam00_equiv :
    ∃ endSt,
      Jvm.runJvmRes (qahHooks qahExecLeaf) 100 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_0_prog
        (initComposeState [(0, .ext (.lambda "onOpenInSettings" 0)), (1, .ext .composer), (2, .i32 0)]
          qahLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.iconButton "onOpenInSettings" [] [.icon "Icons.Filled.OpenInFull" (some "OpenInSettings") []]] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem qah_lam01_equiv (isFavorite : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (qahHooks qahExecLeaf) 120 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_1_prog
        (initComposeState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 0)]
          qahLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.plainTooltip [] [.text (if isFavorite then "RemoveSettingFromQuickAccess" else "AddSettingToQuickAccess") []]] := by
  cases isFavorite <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem qah_lam02_equiv (isFavorite : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (qahHooks qahExecLeaf) 120 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_2_prog
        (initComposeState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext (.lambda "setIsFavorite" 0)), (2, .ext .composer), (3, .i32 0)]
          qahLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.iconToggleButton isFavorite "setIsFavorite" []
          [if isFavorite then
            .icon "Icons.Filled.Bookmark" (some "RemoveSettingFromQuickAccess") []
           else
            .icon "Icons.Outlined.BookmarkBorder" (some "AddSettingToQuickAccess") []]] := by
  cases isFavorite <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

/-- UI Theorem 4: `updateScope` recomposition lambda (`lambda$1`) forwards exact parameters,
    `updateChangedFlags(changed ||| 1)`, and `$default`; plus `ComposableSingletons` `<init>`, `<clinit>`,
    and singleton getters. -/
theorem quickAccessSettingHeader_updateScope_lambda_equiv (isFavorite hasOpen : Bool) (changed defMask : UInt32) :
    let openArg : QahVal := if hasOpen then .ext (.lambda "onOpenInSettings" 0) else .null
    (∃ endSt,
      Jvm.runJvmRes qahBaseHooks 30 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_1_prog
        (initComposeState
          [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext (.lambda "setIsFavorite" 0)), (2, .ext (.modifier [])),
           (3, openArg), (4, .i32 changed), (5, .i32 defMask), (6, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.i32 (if isFavorite then 1 else 0), .ext (.lambda "setIsFavorite" 0), .ext (.modifier []),
          openArg, .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) ∧
    Jvm.runJvm qahBaseHooks 10 ComposableSingletons_QuickAccessSettingHeaderKt_init_prog
      (initComposeState [(0, .ext (.user .singletonsObj))]) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes qahBaseHooks 60 ComposableSingletons_QuickAccessSettingHeaderKt_clinit_prog
        (initComposeState []) = some (.unit, endSt) ∧
      Jvm.runJvm qahBaseHooks 20
        ComposableSingletons_QuickAccessSettingHeaderKt_getLambda_1125326365_ComposeLife_ui_settings_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 1125326365 qahSing1125Sig 0)) ∧
      Jvm.runJvm qahBaseHooks 20
        ComposableSingletons_QuickAccessSettingHeaderKt_getLambda__768061621_ComposeLife_ui_settings_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 3526905675 qahSingNeg768Sig 0 3)) ∧
      Jvm.runJvm qahBaseHooks 20
        ComposableSingletons_QuickAccessSettingHeaderKt_getLambda_994310481_ComposeLife_ui_settings_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 994310481 qahSing994Sig 0))) :=
  ⟨⟨_, rfl, rfl, rfl⟩, rfl, ⟨_, rfl, rfl, rfl, rfl⟩⟩

end UiSettings.KotlinJvmVerification

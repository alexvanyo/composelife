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
import Jvm.Tactics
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

/-- Domain extension for `ActionCardNavigationBarKt` Compose UI bytecode verification.
    `actionCardState` carries a concrete object identity ID modeling `CellUniverseActionCardState`
    (anonymous object inheriting `Any.equals`); its mutable snapshot-backed active tab lives on `NavBarUserHeap`. -/
inductive NavBarUserExt where
  | actionCardState (id : Nat)
  | inlineNavState (tab : ActionCardTab)
  | backstackEntry (tab : ActionCardTab)
  | tabDest (tab : ActionCardTab)
  | stringsSingleton
  | paramStr (key : String)
  | singletonsObj
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking mutable active tab per `actionCardState` ID and tab click dispatch. -/
structure NavBarUserHeap where
  actionCardTabs : List (Nat × ActionCardTab) := []
  clickedTab : Option ActionCardTab := none
  deriving DecidableEq, Repr, Inhabited

def lookupActionCardTab? (hp : NavBarUserHeap) (id : Nat) : Option ActionCardTab :=
  (hp.actionCardTabs.find? (fun (k, _) => k == id)).map Prod.snd

abbrev NavBarExt := ComposeExt NavBarUserExt
abbrev NavBarHeap := ComposeHeap NavBarUserExt NavBarUserHeap
abbrev NavBarVal := Jvm.JvmVal NavBarExt

def navLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt.ActionCardNavigationBar$lambda$1:(Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState;Landroidx/compose/foundation/layout/RowScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def navLam11Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt.ActionCardNavigationBar$lambda$1$1:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def navLam13Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt.ActionCardNavigationBar$lambda$1$3:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def navLam15Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt.ActionCardNavigationBar$lambda$1$5:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def navSingSpeedSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt._get_lambda_1867934115_$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def navSingEditSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt._get_lambda_1605994714_$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def navSingSettingsSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt._get_lambda__476556645_$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def speedClickCls : String :=
  "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$1$1"

def editClickCls : String :=
  "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$3$1"

def settingsClickCls : String :=
  "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$5$1"

/-- Active composer heap for standalone composable lambda invocation (inside an active parent group). -/
def navBarLambdaInitHeap (user : NavBarUserHeap := {}) : NavBarHeap :=
  { composer := Compose.startRestartGroup {} 0, user := user }

private def navBarDescArity_len_6 (cls method _ : String) : Option Nat :=
  match method with
  | "<init>" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$1$1" => some 1
    | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$3$1" => some 1
    | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$5$1" => some 1
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt" => some 0
    | "java/lang/Object" => some 0
    | "kotlin/jvm/internal/AdaptedFunctionReference" => some 6
    | _ => none
  | "invoke" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$1$1" => some 0
    | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$3$1" => some 0
    | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$5$1" => some 0
    | _ => none
  | _ => none

private def navBarDescArity_len_7 (cls method _ : String) : Option Nat :=
  match method with
  | "changed" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | "getEdit" =>
    match cls with
    | "androidx/compose/material/icons/filled/EditKt" => some 1
    | "androidx/compose/material/icons/outlined/EditKt" => some 1
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 1
    | _ => none
  | "getZero" =>
    match cls with
    | "com/alexvanyo/composelife/ui/util/WindowInsetsExtensionsKt" => some 1
    | _ => none
  | _ => none

private def navBarDescArity_len_8 (cls method _ : String) : Option Nat :=
  match method with
  | "getEmpty" =>
    match cls with
    | "androidx/compose/runtime/Composer$Companion" => some 0
    | _ => none
  | "getSpeed" =>
    match cls with
    | "androidx/compose/material/icons/filled/SpeedKt" => some 1
    | "androidx/compose/material/icons/outlined/SpeedKt" => some 1
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 1
    | _ => none
  | "getValue" =>
    match cls with
    | "androidx/compose/runtime/State" => some 0
    | "com/alexvanyo/composelife/navigation/BackstackEntry" => some 0
    | _ => none
  | _ => none

private def navBarDescArity_len_10 (cls method _ : String) : Option Nat :=
  match method with
  | "unbox-impl" =>
    match cls with
    | "androidx/compose/ui/graphics/Color" => some 0
    | _ => none
  | _ => none

private def navBarDescArity_len_11 (cls method _ : String) : Option Nat :=
  match method with
  | "getSettings" =>
    match cls with
    | "androidx/compose/material/icons/filled/SettingsKt" => some 1
    | "androidx/compose/material/icons/outlined/SettingsKt" => some 1
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 1
    | _ => none
  | "updateScope" =>
    match cls with
    | "androidx/compose/runtime/ScopeUpdateScope" => some 1
    | _ => none
  | _ => none

private def navBarDescArity_len_12 (cls method _ : String) : Option Nat :=
  match method with
  | "Icon-ww6aTOc" =>
    match cls with
    | "androidx/compose/material3/IconKt" => some 7
    | _ => none
  | "Text-Nvy7gAk" =>
    match cls with
    | "androidx/compose/material3/TextKt" => some 22
    | _ => none
  | _ => none

private def navBarDescArity_len_13 (cls method _ : String) : Option Nat :=
  match method with
  | "shouldExecute" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 2
    | _ => none
  | "traceEventEnd" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 0
    | _ => none
  | _ => none

private def navBarDescArity_len_14 (cls method _ : String) : Option Nat :=
  match method with
  | "getColorScheme" =>
    match cls with
    | "androidx/compose/material3/MaterialTheme" => some 2
    | _ => none
  | "skipToGroupEnd" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | _ => none

private def navBarDescArity_len_15 (cls method _ : String) : Option Nat :=
  match method with
  | "changedInstance" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | "endReplaceGroup" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "endRestartGroup" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "getCurrentEntry" =>
    match cls with
    | "com/alexvanyo/composelife/navigation/NavigationStateKt" => some 1
    | _ => none
  | "rememberedValue" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "traceEventStart" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 4
    | _ => none
  | _ => none

private def navBarDescArity_len_17 (cls method desc : String) : Option Nat :=
  match method with
  | "LambdaMetafactory" =>
    match cls with
    | "<invokedynamic-packed>" =>
      match desc with
      | "()Lkotlin/jvm/functions/Function2;" => some 2
      | "(Z)Lkotlin/jvm/functions/Function2;" => some 18
      | "(Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState;)Lkotlin/jvm/functions/Function3;" => some 19
      | "(Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState;ZLandroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 82
      | _ => none
    | _ => none
  | "NavigationBarItem" =>
    match cls with
    | "androidx/compose/material3/NavigationBarKt" => some 13
    | _ => none
  | "isTraceInProgress" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 0
    | _ => none
  | "sourceInformation" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 2
    | _ => none
  | "startReplaceGroup" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | "startRestartGroup" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | _ => none

private def navBarDescArity_len_18 (cls method _ : String) : Option Nat :=
  match method with
  | "updateChangedFlags" =>
    match cls with
    | "androidx/compose/runtime/RecomposeScopeImplKt" => some 1
    | _ => none
  | _ => none

private def navBarDescArity_len_21 (cls method _ : String) : Option Nat :=
  match method with
  | "NavigationBar-HsRjFd4" =>
    match cls with
    | "androidx/compose/material3/NavigationBarKt" => some 9
    | _ => none
  | "checkNotNullParameter" =>
    match cls with
    | "kotlin/jvm/internal/Intrinsics" => some 2
    | _ => none
  | "onEditClicked$default" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState" => some 4
    | _ => none
  | "updateRememberedValue" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | _ => none

private def navBarDescArity_len_22 (cls method _ : String) : Option Nat :=
  match method with
  | "onSpeedClicked$default" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState" => some 4
    | _ => none
  | _ => none

private def navBarDescArity_len_23 (cls method _ : String) : Option Nat :=
  match method with
  | "ActionCardNavigationBar" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt" => some 6
    | _ => none
  | _ => none

private def navBarDescArity_len_24 (cls method _ : String) : Option Nat :=
  match method with
  | "composableLambdaInstance" =>
    match cls with
    | "androidx/compose/runtime/internal/ComposableLambdaKt" => some 3
    | _ => none
  | "getInlineNavigationState" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState" => some 0
    | _ => none
  | "rememberComposableLambda" =>
    match cls with
    | "androidx/compose/runtime/internal/ComposableLambdaKt" => some 5
    | _ => none
  | _ => none

private def navBarDescArity_len_25 (cls method _ : String) : Option Nat :=
  match method with
  | "onSettingsClicked$default" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState" => some 4
    | _ => none
  | _ => none

private def navBarDescArity_len_26 (cls method _ : String) : Option Nat :=
  match method with
  | "sourceInformationMarkerEnd" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 1
    | _ => none
  | _ => none

private def navBarDescArity_len_27 (cls method _ : String) : Option Nat :=
  match method with
  | "animateColorAsState-euL9pac" =>
    match cls with
    | "androidx/compose/animation/SingleValueAnimationKt" => some 7
    | _ => none
  | "parameterizedStringResource" =>
    match cls with
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" => some 3
    | _ => none
  | _ => none

private def navBarDescArity_len_28 (cls method _ : String) : Option Nat :=
  match method with
  | "sourceInformationMarkerStart" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 3
    | _ => none
  | _ => none

private def navBarDescArity_len_30 (cls method _ : String) : Option Nat :=
  match method with
  | "getSurfaceContainerLow-0d7_KjU" =>
    match cls with
    | "androidx/compose/material3/ColorScheme" => some 0
    | _ => none
  | _ => none

private def navBarDescArity_len_31 (cls method _ : String) : Option Nat :=
  match method with
  | "getSurfaceContainerHigh-0d7_KjU" =>
    match cls with
    | "androidx/compose/material3/ColorScheme" => some 0
    | _ => none
  | _ => none

private def navBarDescArity_len_32 (cls method _ : String) : Option Nat :=
  match method with
  | "ActionCardNavigationBar$lambda$0" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt" => some 1
    | _ => none
  | _ => none

private def navBarDescArity_len_39 (cls method _ : String) : Option Nat :=
  match method with
  | "getLambda$-476556645$ComposeLife_ui_app" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt" => some 0
    | _ => none
  | "getLambda$1605994714$ComposeLife_ui_app" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt" => some 0
    | _ => none
  | "getLambda$1867934115$ComposeLife_ui_app" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt" => some 0
    | _ => none
  | _ => none

def navBarDescArity (cls method desc : String) : Option Nat :=
  match method.utf8ByteSize with
  | 6 => navBarDescArity_len_6 cls method ""
  | 7 => navBarDescArity_len_7 cls method ""
  | 8 => navBarDescArity_len_8 cls method ""
  | 10 => navBarDescArity_len_10 cls method ""
  | 11 => navBarDescArity_len_11 cls method ""
  | 12 => navBarDescArity_len_12 cls method ""
  | 13 => navBarDescArity_len_13 cls method ""
  | 14 => navBarDescArity_len_14 cls method ""
  | 15 => navBarDescArity_len_15 cls method ""
  | 17 => navBarDescArity_len_17 cls method desc
  | 18 => navBarDescArity_len_18 cls method ""
  | 21 => navBarDescArity_len_21 cls method ""
  | 22 => navBarDescArity_len_22 cls method ""
  | 23 => navBarDescArity_len_23 cls method ""
  | 24 => navBarDescArity_len_24 cls method ""
  | 25 => navBarDescArity_len_25 cls method ""
  | 26 => navBarDescArity_len_26 cls method ""
  | 27 => navBarDescArity_len_27 cls method ""
  | 28 => navBarDescArity_len_28 cls method ""
  | 30 => navBarDescArity_len_30 cls method ""
  | 31 => navBarDescArity_len_31 cls method ""
  | 32 => navBarDescArity_len_32 cls method ""
  | 39 => navBarDescArity_len_39 cls method ""
  | _ => none

/-- Minimal non-recursive hooks for executing the 3 tab click lambda `invoke()V` bodies. -/
private def navClickLeafHooks : Jvm.JvmHooks NavBarExt NavBarHeap :=
  mkComposeHooks
    (descArity := navBarDescArity)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .actionCardState _, "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState" =>
        some (.ext (.user u))
      | _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState", "onSpeedClicked$default",
          [.ext (.user (.actionCardState _)), _, _, _] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with clickedTab := some .speed } })
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState", "onEditClicked$default",
          [.ext (.user (.actionCardState _)), _, _, _] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with clickedTab := some .edit } })
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState", "onSettingsClicked$default",
          [.ext (.user (.actionCardState _)), _, _, _] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with clickedTab := some .settings } })
      | _, _, _ => none)

/-- Compositional hooks for `ActionCardNavigationBarKt`, its 3 tab click lambdas, and `ComposableSingletons`:
    threads `(jh, hp)` through `runChild`, captures actual `recomposeArgs`, and fails closed (`none`) on child failure. -/
def navBarHooks
    (runChild : String → List NavBarVal → Jvm.JvmHeap NavBarExt → NavBarHeap →
      Option (List UiNode × Jvm.JvmHeap NavBarExt × NavBarHeap)) :
    Jvm.JvmHooks NavBarExt NavBarHeap :=
  mkComposeHooks
    (userEqualsModeled := fun
      | .stringsSingleton | .singletonsObj | .paramStr _ | .actionCardState _ => true
      | _ => false)
    (userRefEq? := fun a b =>
      match a, b with
      | .stringsSingleton, .stringsSingleton => some true
      | .singletonsObj, .singletonsObj => some true
      | .actionCardState i1, .actionCardState i2 => some (i1 == i2)
      | .stringsSingleton, .singletonsObj | .singletonsObj, .stringsSingleton => some false
      | .stringsSingleton, .actionCardState _ | .actionCardState _, .stringsSingleton => some false
      | .singletonsObj, .actionCardState _ | .actionCardState _, .singletonsObj => some false
      | _, _ => none)
    (isSubtypeOf := fun a b =>
      a == b || b == "java/lang/Object" ||
      (b == "kotlin/jvm/functions/Function0" &&
        (a == speedClickCls || a == editClickCls || a == settingsClickCls)))
    (userCheckCast := fun cls u =>
      match u, cls with
      | .backstackEntry _, "com/alexvanyo/composelife/navigation/BackstackEntry" => some (.ext (.user u))
      | .actionCardState _, "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState" =>
        some (.ext (.user u))
      | _, _ => none)
    (descArity := navBarDescArity)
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
        | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt", "lambda$1867934115"
        | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt", "lambda$1605994714"
        | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt", "lambda$-476556645" =>
          some .null
        | "com/alexvanyo/composelife/ui/app/resources/Strings", "INSTANCE" =>
          some (.ext (.user .stringsSingleton))
        | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable" =>
          some (.i32 0)
        | _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState", "getInlineNavigationState",
          [.ext (.user (.actionCardState id))] =>
        (lookupActionCardTab? st.heap.user id).map fun tab =>
          (some (.ext (.user (.inlineNavState tab))), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method desc args =>
      match cls, method, desc, args with
      | "com/alexvanyo/composelife/navigation/BackstackEntry", "getValue", _,
          [.ext (.user (.backstackEntry tab))] =>
        some (some (.ext (.user (.tabDest tab))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt",
          "getLambda$1867934115$ComposeLife_ui_app", _, [.ext (.user .singletonsObj)] =>
        match st.jvmHeap.getStatic?
            "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt"
            "lambda$1867934115" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none =>
          let (id, hp') := allocLambda st.heap navSingSpeedSig []
          let v : NavBarVal := .ext (.composableLambda 1867934115 navSingSpeedSig id)
          let jh' := st.jvmHeap.setStatic
            "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt"
            "lambda$1867934115" v
          some (some v, jh', hp')
      | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt",
          "getLambda$1605994714$ComposeLife_ui_app", _, [.ext (.user .singletonsObj)] =>
        match st.jvmHeap.getStatic?
            "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt"
            "lambda$1605994714" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none =>
          let (id, hp') := allocLambda st.heap navSingEditSig []
          let v : NavBarVal := .ext (.composableLambda 1605994714 navSingEditSig id)
          let jh' := st.jvmHeap.setStatic
            "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt"
            "lambda$1605994714" v
          some (some v, jh', hp')
      | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt",
          "getLambda$-476556645$ComposeLife_ui_app", _, [.ext (.user .singletonsObj)] =>
        match st.jvmHeap.getStatic?
            "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt"
            "lambda$-476556645" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none =>
          let (id, hp') := allocLambda st.heap navSingSettingsSig []
          let v : NavBarVal := .ext (.composableLambda 3818410651 navSingSettingsSig id)
          let jh' := st.jvmHeap.setStatic
            "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt"
            "lambda$-476556645" v
          some (some v, jh', hp')
      | cls, "invoke", "()V", [selfVal] =>
        let prog? : Option (List Jvm.JvmInstr) :=
          if cls == speedClickCls then some ActionCardNavigationBarKt_ActionCardNavigationBar_1_1_1_invoke_prog
          else if cls == editClickCls then some ActionCardNavigationBarKt_ActionCardNavigationBar_1_3_1_invoke_prog
          else if cls == settingsClickCls then some ActionCardNavigationBarKt_ActionCardNavigationBar_1_5_1_invoke_prog
          else none
        match prog? with
        | some prog =>
          match Jvm.runJvmRes navClickLeafHooks 20 prog (initComposeState [(0, selfVal)] st.heap st.jvmHeap) with
          | some (_, endSt) => some (none, endSt.jvmHeap, endSt.heap)
          | none => none
        | none => none
      | _, _, _, _ => none)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt", "<init>", [recv] =>
        if recv.isRef && !recv.isNull then some (none, st.jvmHeap, st.heap) else none
      | cls, "<init>", [.allocRef allocCls, recv@(.ext (.user (.actionCardState _)))] =>
        if allocCls == cls && (cls == speedClickCls || cls == editClickCls || cls == settingsClickCls) then
          let (addr, jh') := st.jvmHeap.alloc (.instance cls [("receiver", recv)])
          some (some (.heapRef addr), jh', st.heap)
        else none
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/navigation/NavigationStateKt", "getCurrentEntry",
          [.ext (.user (.inlineNavState tab))] =>
        some (some (.ext (.user (.backstackEntry tab))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/util/WindowInsetsExtensionsKt", "getZero",
          [.ext (.windowInsets "Companion")] =>
        some (some (.ext (.windowInsets "Zero")), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt", "getSpeed",
          [.ext (.user .stringsSingleton)] =>
        some (some (.ext (.user (.paramStr "Speed"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt", "getEdit",
          [.ext (.user .stringsSingleton)] =>
        some (some (.ext (.user (.paramStr "Edit"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt", "getSettings",
          [.ext (.user .stringsSingleton)] =>
        some (some (.ext (.user (.paramStr "Settings"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
          "parameterizedStringResource", [.ext (.user (.paramStr k)), _, _] =>
        some (some (.str k), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState", "onSpeedClicked$default",
          [.ext (.user (.actionCardState _)), _, _, _] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with clickedTab := some .speed } })
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState", "onEditClicked$default",
          [.ext (.user (.actionCardState _)), _, _, _] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with clickedTab := some .edit } })
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState", "onSettingsClicked$default",
          [.ext (.user (.actionCardState _)), _, _, _] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with clickedTab := some .settings } })
      | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt", "ActionCardNavigationBar$lambda$0", args =>
        evalLiftedStatic (mkComposeHooks (descArity := navBarDescArity)) 30
          ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_0_prog args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt", "ActionCardNavigationBar", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _, _ => none)
    (invokeComposableLambda := fun target caps _ jh hp =>
      match runChild target caps jh hp with
      | some (ns, jh', hp') =>
        let hp'' :=
          match hp'.frameStack with
          | f :: rest => { hp' with frameStack := { f with children := f.children ++ ns } :: rest }
          | [] => { hp' with rootNodes := hp'.rootNodes ++ ns }
        some (jh', hp'')
      | none => none)

/-- Base (non-recursive) hooks for icon lambdas, singleton label lambdas, click lambdas, `lambda$0`, and `lambda$2`. -/
def navBarBaseHooks : Jvm.JvmHooks NavBarExt NavBarHeap :=
  navBarHooks (fun _ _ _ _ => none)

/-- Real lifted execution of the 3 tab icon lambdas (`lambda$1$1`, `lambda$1$3`, `lambda$1$5`)
    and the 3 `ComposableSingletons` tab label lambdas (`Speed`, `Edit`, `Settings`),
    dispatching on capture shape before checking exact `target` to minimize kernel string comparisons. -/
def navBarExecIcon (target : String) (caps : List NavBarVal)
    (jh : Jvm.JvmHeap NavBarExt) (hp : NavBarHeap) :
    Option (List UiNode × Jvm.JvmHeap NavBarExt × NavBarHeap) :=
  let innerHp : NavBarHeap := { hp with frameStack := [], rootNodes := [] }
  let runProg (fuel : Nat) (prog : List Jvm.JvmInstr) (locals : List (Nat × NavBarVal)) :=
    match Jvm.runJvmResFast navBarBaseHooks fuel prog 0 prog (initComposeState locals innerHp jh) with
    | some (_, endSt) =>
      let hp' : NavBarHeap :=
        { hp with
          composer := endSt.heap.composer
          lambdas := endSt.heap.lambdas
          nextLambdaId := endSt.heap.nextLambdaId
          user := endSt.heap.user }
      some (endSt.heap.rootNodes, endSt.jvmHeap, hp')
    | none => none
  match caps with
  | [] =>
    if target == navSingSpeedSig then
      runProg 100 ComposableSingletons_ActionCardNavigationBarKt__get_lambda_1867934115__lambda_0_prog
        [(0, .ext .composer), (1, .i32 0)]
    else if target == navSingEditSig then
      runProg 100 ComposableSingletons_ActionCardNavigationBarKt__get_lambda_1605994714__lambda_0_prog
        [(0, .ext .composer), (1, .i32 0)]
    else if target == navSingSettingsSig then
      runProg 100 ComposableSingletons_ActionCardNavigationBarKt__get_lambda__476556645__lambda_0_prog
        [(0, .ext .composer), (1, .i32 0)]
    else none
  | [selVal] =>
    if target == navLam11Sig then
      runProg 80 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_1_prog
        [(0, selVal), (1, .ext .composer), (2, .i32 0)]
    else if target == navLam13Sig then
      runProg 80 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_3_prog
        [(0, selVal), (1, .ext .composer), (2, .i32 0)]
    else if target == navLam15Sig then
      runProg 80 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_5_prog
        [(0, selVal), (1, .ext .composer), (2, .i32 0)]
    else none
  | _ => none

/-- Real lifted execution of the `NavigationBar` content lambda (`lambda$1`),
    threading `(jh, hp)` and failing closed (`none`) on unknown target or child failure. -/
def navBarExecBody (target : String) (caps : List NavBarVal)
    (jh : Jvm.JvmHeap NavBarExt) (hp : NavBarHeap) :
    Option (List UiNode × Jvm.JvmHeap NavBarExt × NavBarHeap) :=
  let innerHp : NavBarHeap := { hp with frameStack := [], rootNodes := [] }
  match caps with
  | [stateVal] =>
    if target == navLam1Sig then
      match Jvm.runJvmResFast (navBarHooks navBarExecIcon) 350
          ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_prog 0
          ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_prog
          (initComposeState [(0, stateVal), (1, .ext .rowScope), (2, .ext .composer), (3, .i32 0)] innerHp jh) with
      | some (_, endSt) =>
        let hp' : NavBarHeap :=
          { hp with
            composer := endSt.heap.composer
            lambdas := endSt.heap.lambdas
            nextLambdaId := endSt.heap.nextLambdaId
            user := endSt.heap.user }
        some (endSt.heap.rootNodes, endSt.jvmHeap, hp')
      | none => none
    else none
  | _ => none

def navBarInitHeap (tab : ActionCardTab) : NavBarHeap :=
  { user := { actionCardTabs := [(0, tab)] } }

def navBarInitState (tab : ActionCardTab) (isElevated : Bool)
    (hp : NavBarHeap := navBarInitHeap tab) (jh : Jvm.JvmHeap NavBarExt := {}) : Jvm.JvmState NavBarExt NavBarHeap :=
  initComposeState
    [(0, .ext (.user (.actionCardState 0))), (1, .i32 (if isElevated then 1 else 0)),
     (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
    hp jh

theorem navBar_singSpeed_equiv :
    ∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 100 ComposableSingletons_ActionCardNavigationBarKt__get_lambda_1867934115__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)] (navBarLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "Speed" []] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

theorem navBar_singEdit_equiv :
    ∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 100 ComposableSingletons_ActionCardNavigationBarKt__get_lambda_1605994714__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)] (navBarLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "Edit" []] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

theorem navBar_singSettings_equiv :
    ∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 100 ComposableSingletons_ActionCardNavigationBarKt__get_lambda__476556645__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)] (navBarLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "Settings" []] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

theorem navBar_lam11_equiv (sel : Bool) :
    ∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 80 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_1_prog
        (initComposeState [(0, .i32 (if sel then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
          (navBarLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.icon (if sel then "Icons.Filled.Speed" else "Icons.Outlined.Speed") (some "") []] := by
  cases sel <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

theorem navBar_lam13_equiv (sel : Bool) :
    ∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 80 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_3_prog
        (initComposeState [(0, .i32 (if sel then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
          (navBarLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.icon (if sel then "Icons.Filled.Edit" else "Icons.Outlined.Edit") (some "") []] := by
  cases sel <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

theorem navBar_lam15_equiv (sel : Bool) :
    ∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 80 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_5_prog
        (initComposeState [(0, .i32 (if sel then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
          (navBarLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.icon (if sel then "Icons.Filled.Settings" else "Icons.Outlined.Settings") (some "") []] := by
  cases sel <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

private theorem navBar_lam1_speed_equiv :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecIcon) 350 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .ext .rowScope), (2, .ext .composer), (3, .i32 0)]
          (navBarLambdaInitHeap { actionCardTabs := [(0, .speed)] })) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [ .navigationBarItem true speedClickCls [.icon "Icons.Filled.Speed" (some "") []] [.text "Speed" []] [],
          .navigationBarItem false editClickCls [.icon "Icons.Outlined.Edit" (some "") []] [.text "Edit" []] [],
          .navigationBarItem false settingsClickCls [.icon "Icons.Outlined.Settings" (some "") []] [.text "Settings" []] [] ] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

private theorem navBar_lam1_edit_equiv :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecIcon) 350 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .ext .rowScope), (2, .ext .composer), (3, .i32 0)]
          (navBarLambdaInitHeap { actionCardTabs := [(0, .edit)] })) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [ .navigationBarItem false speedClickCls [.icon "Icons.Outlined.Speed" (some "") []] [.text "Speed" []] [],
          .navigationBarItem true editClickCls [.icon "Icons.Filled.Edit" (some "") []] [.text "Edit" []] [],
          .navigationBarItem false settingsClickCls [.icon "Icons.Outlined.Settings" (some "") []] [.text "Settings" []] [] ] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

private theorem navBar_lam1_settings_equiv :
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecIcon) 350 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .ext .rowScope), (2, .ext .composer), (3, .i32 0)]
          (navBarLambdaInitHeap { actionCardTabs := [(0, .settings)] })) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [ .navigationBarItem false speedClickCls [.icon "Icons.Outlined.Speed" (some "") []] [.text "Speed" []] [],
          .navigationBarItem false editClickCls [.icon "Icons.Outlined.Edit" (some "") []] [.text "Edit" []] [],
          .navigationBarItem true settingsClickCls [.icon "Icons.Filled.Settings" (some "") []] [.text "Settings" []] [] ] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

theorem navBar_lam1_equiv (tab : ActionCardTab) :
    let speedSel := tab == .speed
    let editSel := tab == .edit
    let settingsSel := tab == .settings
    ∃ endSt,
      Jvm.runJvmRes (navBarHooks navBarExecIcon) 350 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .ext .rowScope), (2, .ext .composer), (3, .i32 0)]
          (navBarLambdaInitHeap { actionCardTabs := [(0, tab)] })) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [ .navigationBarItem speedSel speedClickCls
            [.icon (if speedSel then "Icons.Filled.Speed" else "Icons.Outlined.Speed") (some "") []]
            [.text "Speed" []] [],
          .navigationBarItem editSel editClickCls
            [.icon (if editSel then "Icons.Filled.Edit" else "Icons.Outlined.Edit") (some "") []]
            [.text "Edit" []] [],
          .navigationBarItem settingsSel settingsClickCls
            [.icon (if settingsSel then "Icons.Filled.Settings" else "Icons.Outlined.Settings") (some "") []]
            [.text "Settings" []] [] ] := by
  cases tab
  · exact navBar_lam1_speed_equiv
  · exact navBar_lam1_edit_equiv
  · exact navBar_lam1_settings_equiv

/-- UI Theorem 3: End-to-end tab click dispatch — invoking the lifted `$1$1$1`, `$1$3$1`, `$1$5$1`
    `invoke()V` and `invoke()Object` methods dispatches `onSpeedClicked`, `onEditClicked`,
    and `onSettingsClicked` on `CellUniverseActionCardState`. -/
theorem actionCardNavBar_clickLambdas_dispatch_equiv (tab : ActionCardTab) :
    let hSpeed := (({} : Jvm.JvmHeap NavBarExt).alloc
      (.instance speedClickCls [("receiver", .ext (.user (.actionCardState 0)))])).2
    let hEdit := (({} : Jvm.JvmHeap NavBarExt).alloc
      (.instance editClickCls [("receiver", .ext (.user (.actionCardState 0)))])).2
    let hSettings := (({} : Jvm.JvmHeap NavBarExt).alloc
      (.instance settingsClickCls [("receiver", .ext (.user (.actionCardState 0)))])).2
    (∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_1_1_1_invoke_prog
        (initComposeState [(0, .heapRef 0)] (navBarInitHeap tab) hSpeed) = some (.unit, endSt) ∧
      endSt.heap.user.clickedTab = some .speed) ∧
    (∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_1_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 0)] (navBarInitHeap tab) hSpeed) = some (.ext .unitObj, endSt) ∧
      endSt.heap.user.clickedTab = some .speed) ∧
    (∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_1_3_1_invoke_prog
        (initComposeState [(0, .heapRef 0)] (navBarInitHeap tab) hEdit) = some (.unit, endSt) ∧
      endSt.heap.user.clickedTab = some .edit) ∧
    (∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_1_3_1_invoke_1_prog
        (initComposeState [(0, .heapRef 0)] (navBarInitHeap tab) hEdit) = some (.ext .unitObj, endSt) ∧
      endSt.heap.user.clickedTab = some .edit) ∧
    (∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_1_5_1_invoke_prog
        (initComposeState [(0, .heapRef 0)] (navBarInitHeap tab) hSettings) = some (.unit, endSt) ∧
      endSt.heap.user.clickedTab = some .settings) ∧
    (∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_1_5_1_invoke_1_prog
        (initComposeState [(0, .heapRef 0)] (navBarInitHeap tab) hSettings) = some (.ext .unitObj, endSt) ∧
      endSt.heap.user.clickedTab = some .settings) := by
  cases tab <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

private def navClickInitHooks : Jvm.JvmHooks NavBarExt NavBarHeap :=
  { stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "kotlin/jvm/internal/AdaptedFunctionReference", "<init>",
          "(ILjava/lang/Object;Ljava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V",
          _flags :: _sig :: _name :: _owner :: recv :: _arity :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance c fs) =>
          let jh' := st.jvmHeap.set addr (.instance c (("receiver", recv) :: fs))
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      | _, _, _, _ => .inr none }

/-- UI Theorem 3b: `AdaptedFunctionReference` constructors for the 3 tab click lambdas store the
    captured `CellUniverseActionCardState` receiver onto the newly allocated function-reference instance. -/
theorem actionCardNavBar_clickLambdas_init_equiv (stateId : Nat) :
    let hS := (({} : Jvm.JvmHeap NavBarExt).alloc (.instance speedClickCls [])).2
    let hE := (({} : Jvm.JvmHeap NavBarExt).alloc (.instance editClickCls [])).2
    let hT := (({} : Jvm.JvmHeap NavBarExt).alloc (.instance settingsClickCls [])).2
    let recv : NavBarVal := .ext (.user (.actionCardState stateId))
    (∃ endSt,
      Jvm.runJvmRes navClickInitHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_1_1_1_init_prog
        (initComposeState [(0, .heapRef 0), (1, recv)] default hS) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance speedClickCls [("receiver", recv)])) ∧
    (∃ endSt,
      Jvm.runJvmRes navClickInitHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_1_3_1_init_prog
        (initComposeState [(0, .heapRef 0), (1, recv)] default hE) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance editClickCls [("receiver", recv)])) ∧
    (∃ endSt,
      Jvm.runJvmRes navClickInitHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_1_5_1_init_prog
        (initComposeState [(0, .heapRef 0), (1, recv)] default hT) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance settingsClickCls [("receiver", recv)])) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- UI Theorem 5: `State` delegate (`lambda$0`), `updateScope` (`lambda$2`) forwarding exact arguments +
    `updateChangedFlags (changed ||| 1)` + `defMask`, and `ComposableSingletons` `<init>`, `<clinit>`, and getters. -/
theorem actionCardNavBar_helpers_equiv (c : UInt64) (tab : ActionCardTab)
    (isElevated : Bool) (changed defMask : UInt32) :
    Jvm.runJvm navBarBaseHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_0_prog
      (initComposeState [(0, .ext (.stateVal c))]) = some (.i64 c) ∧
    (∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 20 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_2_prog
        (initComposeState
          [(0, .ext (.user (.actionCardState 0))), (1, .i32 (if isElevated then 1 else 0)),
           (2, .ext (.modifier [])), (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]
          (navBarInitHeap tab)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.actionCardState 0)), .i32 (if isElevated then 1 else 0),
          .ext (.modifier []), .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)),
          .i32 defMask]]) ∧
    Jvm.runJvm navBarBaseHooks 10 ComposableSingletons_ActionCardNavigationBarKt_init_prog
      (initComposeState [(0, .ext (.user .singletonsObj))]) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes navBarBaseHooks 60 ComposableSingletons_ActionCardNavigationBarKt_clinit_prog
        (initComposeState []) = some (.unit, endSt) ∧
      Jvm.runJvm navBarBaseHooks 20
        ComposableSingletons_ActionCardNavigationBarKt_getLambda_1867934115_ComposeLife_ui_app_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 1867934115 navSingSpeedSig 0)) ∧
      Jvm.runJvm navBarBaseHooks 20
        ComposableSingletons_ActionCardNavigationBarKt_getLambda_1605994714_ComposeLife_ui_app_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 1605994714 navSingEditSig 0)) ∧
      Jvm.runJvm navBarBaseHooks 20
        ComposableSingletons_ActionCardNavigationBarKt_getLambda__476556645_ComposeLife_ui_app_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 3818410651 navSingSettingsSig 0))) := by
  cases tab <;> cases isElevated <;> exact ⟨rfl, ⟨_, rfl, rfl, rfl⟩, rfl, ⟨_, rfl, rfl, rfl, rfl⟩⟩

end UiApp.KotlinJvmVerification

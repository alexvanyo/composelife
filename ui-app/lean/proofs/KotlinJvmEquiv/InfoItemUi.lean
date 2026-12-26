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
import models.InfoItemUiModel
import theorems.InfoItemUiModelTheorems

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open UiApp.InfoItemUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

/-- Domain extension for `CellUniverseInfoItemKt` Compose UI bytecode verification.
    `contentObj` carries a concrete object identity ID modeling `CellUniverseInfoItemContent`
    (which inherits `Any.equals`); `targetState` models `data class TargetState.Single<Boolean>`. -/
inductive InfoUserExt where
  | contentObj (id : Nat)
  | targetState (current : Bool)
  | singletonsObj
  | textFn
  | semanticsReceiver
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap for `CellUniverseInfoItemKt`: tracks mutable `isChecked` state, label text,
    and the `isEditing` boolean passed to `CellUniverseInfoItemContent.text(isEditing)`. -/
structure InfoUserHeap where
  isChecked : Bool := false
  labelText : String := ""
  lastTextEditingArg : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

abbrev InfoExt := ComposeExt InfoUserExt
abbrev InfoHeap := ComposeHeap InfoUserExt InfoUserHeap
abbrev InfoVal := Jvm.JvmVal InfoExt

private def infoLam0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$0:(Lcom/alexvanyo/composelife/ui/util/TargetState;Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def infoLam000Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$0$0$0:(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;)Lkotlin/Unit;"

private def infoLam010Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$0$1$0:(Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;)Lkotlin/Unit;"

private def infoLam021Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$0$2$1:(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def infoSingletonLamSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt._get_lambda_1574566822_$lambda$0:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def infoItemDescArity_len_2 (cls method _ : String) : Option Nat :=
  match method with
  | "or" =>
    match cls with
    | "com/alexvanyo/composelife/ui/util/TargetStateKt" => some 2
    | _ => none
  | _ => none

private def infoItemDescArity_len_5 (cls method _ : String) : Option Nat :=
  match method with
  | "align" =>
    match cls with
    | "androidx/compose/foundation/layout/BoxScope" => some 2
    | _ => none
  | _ => none

private def infoItemDescArity_len_6 (cls method _ : String) : Option Nat :=
  match method with
  | "<init>" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt" => some 0
    | "java/lang/Object" => some 0
    | _ => none
  | "Spacer" =>
    match cls with
    | "androidx/compose/foundation/layout/SpacerKt" => some 3
    | _ => none
  | "invoke" =>
    match cls with
    | "kotlin/jvm/functions/Function3" => some 3
    | _ => none
  | _ => none

private def infoItemDescArity_len_7 (cls method _ : String) : Option Nat :=
  match method with
  | "changed" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | "endNode" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "getText" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent" => some 0
    | _ => none
  | "useNode" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "valueOf" =>
    match cls with
    | "java/lang/Integer" => some 1
    | _ => none
  | _ => none

private def infoItemDescArity_len_8 (cls method _ : String) : Option Nat :=
  match method with
  | "Checkbox" =>
    match cls with
    | "androidx/compose/material3/CheckboxKt" => some 9
    | _ => none
  | "InfoItem" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt" => some 7
    | _ => none
  | "box-impl" =>
    match cls with
    | "androidx/compose/ui/semantics/Role" => some 1
    | _ => none
  | "getEmpty" =>
    match cls with
    | "androidx/compose/runtime/Composer$Companion" => some 0
    | _ => none
  | "getStart" =>
    match cls with
    | "androidx/compose/foundation/layout/Arrangement" => some 0
    | _ => none
  | "hashCode" =>
    match cls with
    | "java/lang/Long" => some 1
    | _ => none
  | "set-impl" =>
    match cls with
    | "androidx/compose/runtime/Updater" => some 3
    | _ => none
  | _ => none

private def infoItemDescArity_len_9 (cls method _ : String) : Option Nat :=
  match method with
  | "getCenter" =>
    match cls with
    | "androidx/compose/ui/Alignment$Companion" => some 0
    | _ => none
  | "isChecked" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent" => some 0
    | _ => none
  | "semantics" =>
    match cls with
    | "androidx/compose/ui/semantics/SemanticsModifierKt" => some 3
    | _ => none
  | _ => none

private def infoItemDescArity_len_10 (cls method _ : String) : Option Nat :=
  match method with
  | "createNode" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | "getApplier" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "getCurrent" =>
    match cls with
    | "com/alexvanyo/composelife/ui/util/TargetState" => some 0
    | _ => none
  | "setChecked" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent" => some 1
    | _ => none
  | _ => none

private def infoItemDescArity_len_11 (cls method _ : String) : Option Nat :=
  match method with
  | "getTopStart" =>
    match cls with
    | "androidx/compose/ui/Alignment$Companion" => some 0
    | _ => none
  | "updateScope" =>
    match cls with
    | "androidx/compose/runtime/ScopeUpdateScope" => some 1
    | _ => none
  | _ => none

private def infoItemDescArity_len_12 (cls method _ : String) : Option Nat :=
  match method with
  | "Text-Nvy7gAk" =>
    match cls with
    | "androidx/compose/material3/TextKt" => some 22
    | _ => none
  | "booleanValue" =>
    match cls with
    | "java/lang/Boolean" => some 0
    | _ => none
  | "getCenterEnd" =>
    match cls with
    | "androidx/compose/ui/Alignment$Companion" => some 0
    | _ => none
  | "getInserting" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "size-3ABfNKs" =>
    match cls with
    | "androidx/compose/foundation/layout/SizeKt" => some 2
    | _ => none
  | _ => none

private def infoItemDescArity_len_13 (cls method _ : String) : Option Nat :=
  match method with
  | "shouldExecute" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 2
    | _ => none
  | "traceEventEnd" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 0
    | _ => none
  | "width-3ABfNKs" =>
    match cls with
    | "androidx/compose/foundation/layout/SizeKt" => some 2
    | _ => none
  | _ => none

private def infoItemDescArity_len_14 (cls method _ : String) : Option Nat :=
  match method with
  | "getConstructor" =>
    match cls with
    | "androidx/compose/ui/node/ComposeUiNode$Companion" => some 0
    | _ => none
  | "getSetModifier" =>
    match cls with
    | "androidx/compose/ui/node/ComposeUiNode$Companion" => some 0
    | _ => none
  | "invalidApplier" =>
    match cls with
    | "androidx/compose/runtime/ComposablesKt" => some 0
    | _ => none
  | "reconcile-impl" =>
    match cls with
    | "androidx/compose/runtime/Updater" => some 2
    | _ => none
  | "skipToGroupEnd" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "weight$default" =>
    match cls with
    | "androidx/compose/foundation/layout/RowScope" => some 6
    | _ => none
  | _ => none

private def infoItemDescArity_len_15 (cls method _ : String) : Option Nat :=
  match method with
  | "AnimatedContent" =>
    match cls with
    | "com/alexvanyo/composelife/ui/util/AnimatedContentKt" => some 13
    | _ => none
  | "ToggleableState" =>
    match cls with
    | "androidx/compose/ui/state/ToggleableStateKt" => some 1
    | _ => none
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
  | "rememberedValue" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "traceEventStart" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 4
    | _ => none
  | _ => none

private def infoItemDescArity_len_16 (cls method _ : String) : Option Nat :=
  match method with
  | "constructor-impl" =>
    match cls with
    | "androidx/compose/runtime/Updater" => some 1
    | "androidx/compose/ui/unit/Dp" => some 1
    | _ => none
  | "rowMeasurePolicy" =>
    match cls with
    | "androidx/compose/foundation/layout/RowKt" => some 4
    | _ => none
  | _ => none

private def infoItemDescArity_len_17 (cls method desc : String) : Option Nat :=
  match method with
  | "LambdaMetafactory" =>
    match cls with
    | "<invokedynamic-packed>" =>
      match desc with
      | "()Lkotlin/jvm/functions/Function1;" => some 1
      | "()Lkotlin/jvm/functions/Function3;" => some 3
      | "(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;)Lkotlin/jvm/functions/Function0;" => some 16
      | "(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;)Lkotlin/jvm/functions/Function3;" => some 19
      | "(Lcom/alexvanyo/composelife/ui/util/TargetState;Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;)Lkotlin/jvm/functions/Function2;" => some 34
      | "(Landroidx/compose/foundation/layout/ColumnScope;Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 98
      | _ => none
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
  | "startReusableNode" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | _ => none

private def infoItemDescArity_len_18 (cls method _ : String) : Option Nat :=
  match method with
  | "AnimatedVisibility" =>
    match cls with
    | "com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt" => some 9
    | _ => none
  | "updateChangedFlags" =>
    match cls with
    | "androidx/compose/runtime/RecomposeScopeImplKt" => some 1
    | _ => none
  | _ => none

private def infoItemDescArity_len_19 (cls method _ : String) : Option Nat :=
  match method with
  | "getCenterVertically" =>
    match cls with
    | "androidx/compose/ui/Alignment$Companion" => some 0
    | _ => none
  | "getCheckbox-o7Vup1c" =>
    match cls with
    | "androidx/compose/ui/semantics/Role$Companion" => some 0
    | _ => none
  | "getSetMeasurePolicy" =>
    match cls with
    | "androidx/compose/ui/node/ComposeUiNode$Companion" => some 0
    | _ => none
  | "materializeModifier" =>
    match cls with
    | "androidx/compose/ui/ComposedModifierKt" => some 2
    | _ => none
  | _ => none

private def infoItemDescArity_len_21 (cls method _ : String) : Option Nat :=
  match method with
  | "checkNotNullParameter" =>
    match cls with
    | "kotlin/jvm/internal/Intrinsics" => some 2
    | _ => none
  | "updateRememberedValue" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | _ => none

private def infoItemDescArity_len_22 (cls method _ : String) : Option Nat :=
  match method with
  | "getSetCompositeKeyHash" =>
    match cls with
    | "androidx/compose/ui/node/ComposeUiNode$Companion" => some 0
    | _ => none
  | _ => none

private def infoItemDescArity_len_23 (cls method _ : String) : Option Nat :=
  match method with
  | "padding-VpY3zN4$default" =>
    match cls with
    | "androidx/compose/foundation/layout/PaddingKt" => some 5
    | _ => none
  | _ => none

private def infoItemDescArity_len_24 (cls method _ : String) : Option Nat :=
  match method with
  | "composableLambdaInstance" =>
    match cls with
    | "androidx/compose/runtime/internal/ComposableLambdaKt" => some 3
    | _ => none
  | "rememberComposableLambda" =>
    match cls with
    | "androidx/compose/runtime/internal/ComposableLambdaKt" => some 5
    | _ => none
  | _ => none

private def infoItemDescArity_len_26 (cls method _ : String) : Option Nat :=
  match method with
  | "sourceInformationMarkerEnd" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 1
    | _ => none
  | _ => none

private def infoItemDescArity_len_27 (cls method _ : String) : Option Nat :=
  match method with
  | "maybeCachedBoxMeasurePolicy" =>
    match cls with
    | "androidx/compose/foundation/layout/BoxKt" => some 2
    | _ => none
  | _ => none

private def infoItemDescArity_len_28 (cls method _ : String) : Option Nat :=
  match method with
  | "sourceInformationMarkerStart" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 3
    | _ => none
  | _ => none

private def infoItemDescArity_len_29 (cls method _ : String) : Option Nat :=
  match method with
  | "getCurrentCompositionLocalMap" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | _ => none

private def infoItemDescArity_len_30 (cls method _ : String) : Option Nat :=
  match method with
  | "getCurrentCompositeKeyHashCode" =>
    match cls with
    | "androidx/compose/runtime/ComposablesKt" => some 2
    | _ => none
  | _ => none

private def infoItemDescArity_len_31 (cls method _ : String) : Option Nat :=
  match method with
  | "getSetResolvedCompositionLocals" =>
    match cls with
    | "androidx/compose/ui/node/ComposeUiNode$Companion" => some 0
    | _ => none
  | _ => none

private def infoItemDescArity_len_34 (cls method _ : String) : Option Nat :=
  match method with
  | "getApplyOnDeactivatedNodeAssertion" =>
    match cls with
    | "androidx/compose/ui/node/ComposeUiNode$Companion" => some 0
    | _ => none
  | "triStateToggleable-oSLSa3U$default" =>
    match cls with
    | "androidx/compose/foundation/selection/ToggleableKt" => some 8
    | _ => none
  | _ => none

private def infoItemDescArity_len_39 (cls method _ : String) : Option Nat :=
  match method with
  | "getLambda$1574566822$ComposeLife_ui_app" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt" => some 0
    | _ => none
  | _ => none

def infoItemDescArity (cls method desc : String) : Option Nat :=
  match method.utf8ByteSize with
  | 2 => infoItemDescArity_len_2 cls method ""
  | 5 => infoItemDescArity_len_5 cls method ""
  | 6 => infoItemDescArity_len_6 cls method ""
  | 7 => infoItemDescArity_len_7 cls method ""
  | 8 => infoItemDescArity_len_8 cls method ""
  | 9 => infoItemDescArity_len_9 cls method ""
  | 10 => infoItemDescArity_len_10 cls method ""
  | 11 => infoItemDescArity_len_11 cls method ""
  | 12 => infoItemDescArity_len_12 cls method ""
  | 13 => infoItemDescArity_len_13 cls method ""
  | 14 => infoItemDescArity_len_14 cls method ""
  | 15 => infoItemDescArity_len_15 cls method ""
  | 16 => infoItemDescArity_len_16 cls method ""
  | 17 => infoItemDescArity_len_17 cls method desc
  | 18 => infoItemDescArity_len_18 cls method ""
  | 19 => infoItemDescArity_len_19 cls method ""
  | 21 => infoItemDescArity_len_21 cls method ""
  | 22 => infoItemDescArity_len_22 cls method ""
  | 23 => infoItemDescArity_len_23 cls method ""
  | 24 => infoItemDescArity_len_24 cls method ""
  | 26 => infoItemDescArity_len_26 cls method ""
  | 27 => infoItemDescArity_len_27 cls method ""
  | 28 => infoItemDescArity_len_28 cls method ""
  | 29 => infoItemDescArity_len_29 cls method ""
  | 30 => infoItemDescArity_len_30 cls method ""
  | 31 => infoItemDescArity_len_31 cls method ""
  | 34 => infoItemDescArity_len_34 cls method ""
  | 39 => infoItemDescArity_len_39 cls method ""
  | _ => none

/-- Active composer heap for standalone composable lambda invocation (inside an active parent group). -/
def infoLambdaInitHeap (user : InfoUserHeap := {}) : InfoHeap :=
  { composer := Compose.startRestartGroup {} 0, user := user }

/-- Compositional hooks for `CellUniverseInfoItemKt` and `ComposableSingletons$CellUniverseInfoItemKt`:
    threads `(st.jvmHeap, st.heap)` through `runAnimContent` and `runAnimVis`, guards `AnimatedVisibility`
    child emission on `vis = true`, captures actual `recomposeArgs`, and fails closed (`none`) on child failure. -/
def infoHooks
    (runAnimContent : String → List InfoVal → Bool → Jvm.JvmHeap InfoExt → InfoHeap →
      Option (List UiNode × Jvm.JvmHeap InfoExt × InfoHeap))
    (runAnimVis : String → List InfoVal → Jvm.JvmHeap InfoExt → InfoHeap →
      Option (List UiNode × Jvm.JvmHeap InfoExt × InfoHeap)) :
    Jvm.JvmHooks InfoExt InfoHeap :=
  mkComposeHooks
    (userEqualsModeled := fun
      | .singletonsObj | .targetState _ | .contentObj _ => true
      | .textFn | .semanticsReceiver => false)
    (userRefEq? := fun a b =>
      match a, b with
      | .singletonsObj, .singletonsObj => some true
      | .contentObj i1, .contentObj i2 => some (i1 == i2)
      | .singletonsObj, .contentObj _ | .contentObj _, .singletonsObj => some false
      | _, _ => none)
    (descArity := infoItemDescArity)
    (userGetStatic := fun st cls field _ =>
      match st.jvmHeap.getStatic? cls field with
      | some v => some v
      | none =>
        match cls, field with
        | "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt", "INSTANCE" =>
          some (.ext (.user .singletonsObj))
        | "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt", "lambda$1574566822" =>
          some .null
        | _, _ => none)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt", "<init>", [recv] =>
        if recv.isRef && !recv.isNull then some (none, st.jvmHeap, st.heap) else none
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent", "isChecked",
          [.ext (.user (.contentObj _))] =>
        some (some (.i32 (if st.heap.user.isChecked then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent", "setChecked",
          [.ext (.user (.contentObj _)), b] =>
        (extractBool? b).map fun bv =>
          (none, st.jvmHeap, { st.heap with user := { st.heap.user with isChecked := bv } })
      | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent", "getText",
          [.ext (.user (.contentObj _))] =>
        some (some (.ext (.user .textFn)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt",
          "getLambda$1574566822$ComposeLife_ui_app", [.ext (.user .singletonsObj)] =>
        match st.jvmHeap.getStatic?
            "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt"
            "lambda$1574566822" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none =>
          let id := st.heap.nextLambdaId
          let hp' := { st.heap with lambdas := (id, infoSingletonLamSig, []) :: st.heap.lambdas, nextLambdaId := id + 1 }
          let v : InfoVal := .ext (.composableLambda 1574566822 infoSingletonLamSig id 3)
          let jh' := st.jvmHeap.setStatic
            "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt"
            "lambda$1574566822" v
          some (some v, jh', hp')
      | _, _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/util/TargetState", "getCurrent", [.ext (.user (.targetState cur))] =>
        some (some (.boxedBool cur), st.jvmHeap, st.heap)
      | "kotlin/jvm/functions/Function3", "invoke",
          [.ext (.user .textFn), .boxedBool b, .ext .composer, _] =>
        some (some (.str st.heap.user.labelText), st.jvmHeap,
          { st.heap with user := { st.heap.user with lastTextEditingArg := some b } })
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/util/TargetStateKt", "or", [.ext (.user (.targetState cur)), b] =>
        (extractBool? b).map fun bv =>
          (some (.ext (.user (.targetState (cur || bv)))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt", "InfoItem", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt", "AnimatedContent",
          [.ext (.user (.targetState cur)), modVal, _, _, _, _, _, _, _, lamVal,
            .ext .composer, .i32 _, .i32 dfltMask] =>
        if (dfltMask &&& 513) != 0 then none
        else
          match extractDefaultedMods? dfltMask 2 modVal, lamVal with
          | some ms, .ext (.composableLambda _ _ capId _) | some ms, .ext (.lambda _ capId _) =>
            match getLambda? st.heap capId with
            | some (t', cs) =>
              match runAnimContent t' cs cur st.jvmHeap st.heap with
              | some (children, jh', hp') =>
                let node := UiNode.animatedContent (if cur then "true" else "false") ms children
                some (none, jh', emitNode hp' node)
              | none => none
            | none => none
          | _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt", "AnimatedVisibility",
          [.ext .columnScope, .ext (.user (.targetState vis)), modVal, _, _, lamVal,
            .ext .composer, .i32 _, .i32 dfltMask] =>
        if (dfltMask &&& 17) != 0 then none
        else
          match extractDefaultedMods? dfltMask 2 modVal, lamVal with
          | some ms, .ext (.composableLambda _ _ capId _) =>
            if vis then
              match getLambda? st.heap capId with
              | some (t', cs) =>
                match runAnimVis t' cs st.jvmHeap st.heap with
                | some (children, jh', hp') =>
                  let node := UiNode.animatedVisibility true ms children
                  some (none, jh', emitNode hp' node)
                | none => none
              | none => none
            else
              some (none, st.jvmHeap, emitNode st.heap (UiNode.animatedVisibility false ms []))
          | _, _ => none
      | _, _, _ => none)

/-- Base (non-recursive) hooks for innermost lambdas (`lambda$0$0$0`, `lambda$0$1$0`, `lambda$0$2$1`, `lambda$1`, and singletons). -/
def infoBaseHooks : Jvm.JvmHooks InfoExt InfoHeap :=
  infoHooks (fun _ _ _ _ _ => none) (fun _ _ _ _ => none)

/-- Real lifted execution of both `AnimatedContent` lambdas (`InfoItem$lambda$0$2$1` and `ComposableSingletons` `lambda$1574566822`),
    passing actual captured arguments from `st.heap.lambdas`, threading `(jh, hp)`, and failing closed (`none`)
    on unknown target, capture mismatch, or execution failure. -/
def infoExecLeaf (target : String) (caps : List InfoVal) (isEditing : Bool)
    (jh : Jvm.JvmHeap InfoExt) (hp : InfoHeap) : Option (List UiNode × Jvm.JvmHeap InfoExt × InfoHeap) :=
  let innerHp : InfoHeap := { hp with frameStack := [], rootNodes := [] }
  match caps with
  | [contentArg] =>
    if target == infoLam021Sig then
      match Jvm.runJvmResFast infoBaseHooks 120 CellUniverseInfoItemKt_InfoItem_lambda_0_2_1_prog 0
          CellUniverseInfoItemKt_InfoItem_lambda_0_2_1_prog
          (initComposeState
            [(0, contentArg), (1, .i32 (if isEditing then 1 else 0)),
             (2, .ext .composer), (3, .i32 0)]
            innerHp jh) with
      | some (_, endSt) =>
        let hp' : InfoHeap :=
          { hp with
            composer := endSt.heap.composer
            lambdas := endSt.heap.lambdas
            nextLambdaId := endSt.heap.nextLambdaId
            user := endSt.heap.user }
        some (endSt.heap.rootNodes, endSt.jvmHeap, hp')
      | none => none
    else none
  | [] =>
    if target == infoSingletonLamSig then
      match Jvm.runJvmResFast infoBaseHooks 120
          ComposableSingletons_CellUniverseInfoItemKt__get_lambda_1574566822__lambda_0_prog 0
          ComposableSingletons_CellUniverseInfoItemKt__get_lambda_1574566822__lambda_0_prog
          (initComposeState [(0, .i32 (if isEditing then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
            innerHp jh) with
      | some (_, endSt) =>
        let hp' : InfoHeap :=
          { hp with
            composer := endSt.heap.composer
            lambdas := endSt.heap.lambdas
            nextLambdaId := endSt.heap.nextLambdaId
            user := endSt.heap.user }
        some (endSt.heap.rootNodes, endSt.jvmHeap, hp')
      | none => none
    else none
  | _ => none

/-- Real lifted execution of `InfoItem$lambda$0` (Box + Row + Text + AnimatedContent),
    threading `(jh, hp)` and failing closed (`none`) on unknown target or execution failure. -/
def infoExecMid (target : String) (caps : List InfoVal)
    (jh : Jvm.JvmHeap InfoExt) (hp : InfoHeap) : Option (List UiNode × Jvm.JvmHeap InfoExt × InfoHeap) :=
  let innerHp : InfoHeap := { hp with frameStack := [], rootNodes := [] }
  if target == infoLam0Sig then
    match caps with
    | [tsArg, contentArg] =>
      match Jvm.runJvmResFast (infoHooks infoExecLeaf (fun _ _ _ _ => none)) 700
          CellUniverseInfoItemKt_InfoItem_lambda_0_prog 0
          CellUniverseInfoItemKt_InfoItem_lambda_0_prog
          (initComposeState [(0, tsArg), (1, contentArg), (2, .ext .composer), (3, .i32 0)]
            innerHp jh) with
      | some (_, endSt) =>
        let hp' : InfoHeap :=
          { hp with
            composer := endSt.heap.composer
            lambdas := endSt.heap.lambdas
            nextLambdaId := endSt.heap.nextLambdaId
            user := endSt.heap.user }
        some (endSt.heap.rootNodes, endSt.jvmHeap, hp')
      | none => none
    | _ => none
  else none

theorem info_singleton_spacer_equiv (isEditing : Bool) :
    ∃ endSt,
      Jvm.runJvmRes infoBaseHooks 120
        ComposableSingletons_CellUniverseInfoItemKt__get_lambda_1574566822__lambda_0_prog
        (initComposeState [(0, .i32 (if isEditing then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
          (infoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = (if isEditing then [.spacer [.sizeDp (Jvm.i32ToFloat32 48).toBits]] else []) := by
  cases isEditing <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

theorem info_lam021_equiv (isEditing isChecked : Bool) :
    ∃ endSt,
      Jvm.runJvmRes infoBaseHooks 120 CellUniverseInfoItemKt_InfoItem_lambda_0_2_1_prog
        (initComposeState
          [(0, .ext (.user (.contentObj 0))), (1, .i32 (if isEditing then 1 else 0)),
           (2, .ext .composer), (3, .i32 0)]
          (infoLambdaInitHeap { isChecked := isChecked })) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = infoItemTrailingUi isEditing isChecked := by
  cases isEditing <;> cases isChecked <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

def infoInitState (isEditing isChecked : Bool) (labelText : String)
    (hp : InfoHeap := { user := { isChecked := isChecked, labelText := labelText } })
    (jh : Jvm.JvmHeap InfoExt := {}) : Jvm.JvmState InfoExt InfoHeap :=
  initComposeState
    [(0, .ext .columnScope), (1, .ext (.user (.contentObj 0))),
     (2, .ext (.user (.targetState isEditing))), (3, .ext (.modifier [])),
     (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
    hp jh

private theorem info_lam0_ff (labelText : String) :
    ∃ endSt,
      Jvm.runJvmRes (infoHooks infoExecLeaf (fun _ _ _ _ => none)) 700
        CellUniverseInfoItemKt_InfoItem_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.targetState false))), (1, .ext (.user (.contentObj 0))),
           (2, .ext .composer), (3, .i32 0)]
          (infoLambdaInitHeap { isChecked := false, labelText := labelText })) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = infoItemBoxUi false false labelText :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

private theorem info_lam0_ft (labelText : String) :
    ∃ endSt,
      Jvm.runJvmRes (infoHooks infoExecLeaf (fun _ _ _ _ => none)) 700
        CellUniverseInfoItemKt_InfoItem_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.targetState false))), (1, .ext (.user (.contentObj 0))),
           (2, .ext .composer), (3, .i32 0)]
          (infoLambdaInitHeap { isChecked := true, labelText := labelText })) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = infoItemBoxUi false true labelText :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

private theorem info_lam0_tf (labelText : String) :
    ∃ endSt,
      Jvm.runJvmRes (infoHooks infoExecLeaf (fun _ _ _ _ => none)) 700
        CellUniverseInfoItemKt_InfoItem_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.targetState true))), (1, .ext (.user (.contentObj 0))),
           (2, .ext .composer), (3, .i32 0)]
          (infoLambdaInitHeap { isChecked := false, labelText := labelText })) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = infoItemBoxUi true false labelText :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

private theorem info_lam0_tt (labelText : String) :
    ∃ endSt,
      Jvm.runJvmRes (infoHooks infoExecLeaf (fun _ _ _ _ => none)) 700
        CellUniverseInfoItemKt_InfoItem_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.targetState true))), (1, .ext (.user (.contentObj 0))),
           (2, .ext .composer), (3, .i32 0)]
          (infoLambdaInitHeap { isChecked := true, labelText := labelText })) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = infoItemBoxUi true true labelText :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl (by jvm_rfl)

theorem info_lam0_equiv (isEditing isChecked : Bool) (labelText : String) :
    ∃ endSt,
      Jvm.runJvmRes (infoHooks infoExecLeaf (fun _ _ _ _ => none)) 700
        CellUniverseInfoItemKt_InfoItem_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.targetState isEditing))), (1, .ext (.user (.contentObj 0))),
           (2, .ext .composer), (3, .i32 0)]
          (infoLambdaInitHeap { isChecked := isChecked, labelText := labelText })) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = infoItemBoxUi isEditing isChecked labelText := by
  cases isEditing <;> cases isChecked
  · exact info_lam0_ff labelText
  · exact info_lam0_ft labelText
  · exact info_lam0_tf labelText
  · exact info_lam0_tt labelText

private def runInfoItemUi (fuel : Nat) (prog : List Jvm.JvmInstr)
    (initSt : Jvm.JvmState InfoExt InfoHeap) :
    Option (InfoVal × List UiNode × Option Bool × Bool × Bool) :=
  (Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) fuel prog 0 prog initSt).map
    fun p => (p.1, p.2.heap.rootNodes, p.2.heap.user.lastTextEditingArg, p.2.heap.skipped,
      p.2.heap.updateScopeLambda.isSome)

private theorem infoItem_ui_tree_case (isEditing isChecked : Bool) (labelText : String)
    (h : runInfoItemUi 300 CellUniverseInfoItemKt_InfoItem_prog (infoInitState isEditing isChecked labelText) =
      some (.unit, infoItemUi isEditing isChecked labelText,
        if isEditing || isChecked then some isEditing else none, false, true)) :
    ∃ endSt,
      Jvm.runJvmRes (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog (infoInitState isEditing isChecked labelText) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = infoItemUi isEditing isChecked labelText ∧
      endSt.heap.user.lastTextEditingArg = (if isEditing || isChecked then some isEditing else none) := by
  unfold runInfoItemUi at h
  cases hr : Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
      CellUniverseInfoItemKt_InfoItem_prog 0 CellUniverseInfoItemKt_InfoItem_prog
      (infoInitState isEditing isChecked labelText) with
  | none => simp [hr] at h
  | some p =>
    rcases p with ⟨ret, st⟩
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, htree, harg, _, _⟩
    exact ⟨st, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, htree, harg⟩

private theorem infoItem_ui_ff (s : String) :
    runInfoItemUi 300 CellUniverseInfoItemKt_InfoItem_prog (infoInitState false false s) =
      some (.unit, infoItemUi false false s, none, false, true) := by jvm_rfl

private theorem infoItem_ui_ft (s : String) :
    runInfoItemUi 300 CellUniverseInfoItemKt_InfoItem_prog (infoInitState false true s) =
      some (.unit, infoItemUi false true s, some false, false, true) := by jvm_rfl

private theorem infoItem_ui_tf (s : String) :
    runInfoItemUi 300 CellUniverseInfoItemKt_InfoItem_prog (infoInitState true false s) =
      some (.unit, infoItemUi true false s, some true, false, true) := by jvm_rfl

private theorem infoItem_ui_tt (s : String) :
    runInfoItemUi 300 CellUniverseInfoItemKt_InfoItem_prog (infoInitState true true s) =
      some (.unit, infoItemUi true true s, some true, false, true) := by jvm_rfl

/-- UI Theorem 1: End-to-end `InfoItem` bytecode composes all lifted child lambdas (threading JVM/Compose heaps),
    guards `AnimatedVisibility` child emission on `isEditing || isChecked`, passes the exact `isEditing` boolean
    to `CellUniverseInfoItemContent.text(isEditing)`, and emits the exact `infoItemUi` tree
    for all `(isEditing, isChecked)` states and symbolic `labelText : String`. -/
theorem infoItem_ui_tree_equiv (isEditing isChecked : Bool) (labelText : String) :
    ∃ endSt,
      Jvm.runJvmRes (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog
        (initComposeState
          [(0, .ext .columnScope), (1, .ext (.user (.contentObj 0))),
           (2, .ext (.user (.targetState isEditing))), (3, .ext (.modifier [])),
           (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          { user := { isChecked := isChecked, labelText := labelText } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = infoItemUi isEditing isChecked labelText ∧
      endSt.heap.user.lastTextEditingArg = (if isEditing || isChecked then some isEditing else none) := by
  cases isEditing <;> cases isChecked
  · exact infoItem_ui_tree_case false false labelText (infoItem_ui_ff labelText)
  · exact infoItem_ui_tree_case false true labelText (infoItem_ui_ft labelText)
  · exact infoItem_ui_tree_case true false labelText (infoItem_ui_tf labelText)
  · exact infoItem_ui_tree_case true true labelText (infoItem_ui_tt labelText)

/-- UI Theorem 2: High-level UI properties directly on the bytecode-emitted tree for symbolic `labelText`:
    - Visibility target equals `isEditing || isChecked`
    - `Box` carries `triStateToggleable(ToggleableState(isChecked), Role.Checkbox)` iff `isEditing = true`
    - `Box` carries `semantics(mergeDescendants = true)` iff visible (`isEditing || isChecked`)
    - Trailing slot emits `Checkbox(checked = isChecked, onCheckedChange = null)` iff `isEditing = true`. -/
theorem infoItem_ui_properties (isEditing isChecked : Bool) (labelText : String) :
    ∃ endSt,
      Jvm.runJvmRes (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog
        (initComposeState
          [(0, .ext .columnScope), (1, .ext (.user (.contentObj 0))),
           (2, .ext (.user (.targetState isEditing))), (3, .ext (.modifier [])),
           (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          { user := { isChecked := isChecked, labelText := labelText } }) =
        some (.unit, endSt) ∧
      UiNode.existsNode (fun | .animatedVisibility v _ _ => v == (isEditing || isChecked) | _ => false)
        endSt.heap.rootNodes = true ∧
      UiNode.existsNode
        (fun
          | .layout "Box" mods _ =>
            mods.any (fun | .triStateToggleable st true (some "Checkbox") _ => st == (if isChecked then "On" else "Off") | _ => false)
          | _ => false)
        endSt.heap.rootNodes = isEditing ∧
      UiNode.existsNode
        (fun | .layout "Box" mods _ => mods.contains (.semantics true) | _ => false)
        endSt.heap.rootNodes = (isEditing || isChecked) ∧
      UiNode.existsNode
        (fun | .checkbox ch none _ => ch == isChecked | _ => false)
        endSt.heap.rootNodes = isEditing := by
  have ⟨endSt, hrun, htree, _⟩ := infoItem_ui_tree_equiv isEditing isChecked labelText
  refine ⟨endSt, hrun, ?_, ?_, ?_, ?_⟩
  · rw [htree]; exact infoItem_visible_iff_editing_or_checked isEditing isChecked labelText
  · rw [htree]; cases isEditing <;> cases isChecked <;> rfl
  · rw [htree]; cases isEditing <;> cases isChecked <;> rfl
  · rw [htree]; cases isEditing <;> cases isChecked <;> rfl

private theorem infoItem_trace_ff (s : String) :
    runComposeUi (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
      CellUniverseInfoItemKt_InfoItem_prog
      (infoInitState false false s { composer := { traceEnabled := true }, user := { isChecked := false, labelText := s } }) =
      some (.unit, infoItemUi false false s, false, true) := by jvm_rfl

private theorem infoItem_trace_ft (s : String) :
    runComposeUi (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
      CellUniverseInfoItemKt_InfoItem_prog
      (infoInitState false true s { composer := { traceEnabled := true }, user := { isChecked := true, labelText := s } }) =
      some (.unit, infoItemUi false true s, false, true) := by jvm_rfl

private theorem infoItem_trace_tf (s : String) :
    runComposeUi (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
      CellUniverseInfoItemKt_InfoItem_prog
      (infoInitState true false s { composer := { traceEnabled := true }, user := { isChecked := false, labelText := s } }) =
      some (.unit, infoItemUi true false s, false, true) := by jvm_rfl

private theorem infoItem_trace_tt (s : String) :
    runComposeUi (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
      CellUniverseInfoItemKt_InfoItem_prog
      (infoInitState true true s { composer := { traceEnabled := true }, user := { isChecked := true, labelText := s } }) =
      some (.unit, infoItemUi true true s, false, true) := by jvm_rfl

/-- UI Theorem 3: End-to-end `InfoItem` executes identically with `traceEnabled = true`,
    exercising `traceEventStart`/`traceEventEnd`. -/
theorem infoItem_traceEnabled_ui_equiv (isEditing isChecked : Bool) (labelText : String) :
    ∃ endSt,
      Jvm.runJvmRes (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog
        (initComposeState
          [(0, .ext .columnScope), (1, .ext (.user (.contentObj 0))),
           (2, .ext (.user (.targetState isEditing))), (3, .ext (.modifier [])),
           (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          { composer := { traceEnabled := true }
            user := { isChecked := isChecked, labelText := labelText } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = infoItemUi isEditing isChecked labelText := by
  cases isEditing <;> cases isChecked
  · exact runComposeUi_ui (sk := false) (hasUpd := true) rfl (infoItem_trace_ff labelText)
  · exact runComposeUi_ui (sk := false) (hasUpd := true) rfl (infoItem_trace_ft labelText)
  · exact runComposeUi_ui (sk := false) (hasUpd := true) rfl (infoItem_trace_tf labelText)
  · exact runComposeUi_ui (sk := false) (hasUpd := true) rfl (infoItem_trace_tt labelText)

def infoRunThreePass (isEditing isChecked : Bool) (labelText : String) :
    Option (InfoVal × InfoVal × InfoVal × Bool × List UiNode × Bool × List UiNode) :=
  let hooks := infoHooks (fun _ _ _ _ _ => none) infoExecMid
  match Jvm.runJvmResFast hooks 300 CellUniverseInfoItemKt_InfoItem_prog 0
      CellUniverseInfoItemKt_InfoItem_prog (infoInitState isEditing isChecked labelText) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast hooks 300 CellUniverseInfoItemKt_InfoItem_prog 0
        CellUniverseInfoItemKt_InfoItem_prog
        (infoInitState isEditing isChecked labelText (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) =>
      match Jvm.runJvmResFast hooks 300 CellUniverseInfoItemKt_InfoItem_prog 0
          CellUniverseInfoItemKt_InfoItem_prog
          (infoInitState (!isEditing) isChecked labelText (beginRecomposeHeap st2.heap) st2.jvmHeap) with
      | none => none
      | some (r3, st3) =>
        some (r1, r2, r3, st2.heap.skipped, st2.heap.rootNodes, st3.heap.skipped, st3.heap.rootNodes)

/-- UI Theorem 5: End-to-end click interaction proof — invoking the lifted `InfoItem$lambda$0$0$0`
    attached to `triStateToggleable`'s `onClick` flips `cellUniverseInfoItemContent.isChecked`. -/
theorem infoItem_onClick_toggles_isChecked (isChecked : Bool) :
    ∃ endSt,
      Jvm.runJvmRes infoBaseHooks 20 CellUniverseInfoItemKt_InfoItem_lambda_0_0_0_prog
        (initComposeState [(0, .ext (.user (.contentObj 0)))]
          { user := { isChecked := isChecked } }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.isChecked = !isChecked := by
  cases isChecked <;> exact ⟨_, rfl, rfl⟩

/-- UI Theorem 6: Empty semantics lambda (`lambda$0$1$0`), `updateScope` recomposition lambda (`lambda$1`)
    preserving exact parameters + `updateChangedFlags (changed ||| 1)` + `defMask`, and
    `ComposableSingletons$CellUniverseInfoItemKt` `<init>`, `<clinit>`, and getter. -/
theorem infoItem_semantics_and_updateScope_lambdas_equiv
    (isEditing : Bool) (changed defMask : UInt32) :
    Jvm.runJvm infoBaseHooks 15 CellUniverseInfoItemKt_InfoItem_lambda_0_1_0_prog
      (initComposeState [(0, .ext (.user .semanticsReceiver))]) = some (.ext .unitObj) ∧
    (∃ endSt,
      Jvm.runJvmRes infoBaseHooks 30 CellUniverseInfoItemKt_InfoItem_lambda_1_prog
        (initComposeState
          [(0, .ext .columnScope), (1, .ext (.user (.contentObj 0))),
           (2, .ext (.user (.targetState isEditing))), (3, .ext (.modifier [])),
           (4, .i32 changed), (5, .i32 defMask), (6, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext .columnScope, .ext (.user (.contentObj 0)), .ext (.user (.targetState isEditing)),
          .ext (.modifier []), .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)),
          .i32 defMask]]) ∧
    Jvm.runJvm infoBaseHooks 10 ComposableSingletons_CellUniverseInfoItemKt_init_prog
      (initComposeState [(0, .ext (.user .singletonsObj))]) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes infoBaseHooks 30 ComposableSingletons_CellUniverseInfoItemKt_clinit_prog
        (initComposeState []) = some (.unit, endSt) ∧
      Jvm.runJvm infoBaseHooks 20
        ComposableSingletons_CellUniverseInfoItemKt_getLambda_1574566822_ComposeLife_ui_app_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 1574566822 infoSingletonLamSig 0 3))) := by
  cases isEditing <;> exact ⟨rfl, ⟨_, rfl, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩

end UiApp.KotlinJvmVerification

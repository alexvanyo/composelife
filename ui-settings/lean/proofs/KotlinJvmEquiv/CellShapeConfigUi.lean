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
set_option maxHeartbeats 1200000

/-- Domain extension for `CellShapeConfigUiKt`. -/
inductive CellShapeUserExt where
  | prefsHolder
  | prefs
  | uiState (optName : String) (sizeSessId cornerSessId : Nat)
  | roundRectState (sizeSessId cornerSessId : Nat)
  | shapeOption (name : String)
  | shapeOptionList
  | shapeOptionImmList
  | shapeCompanion
  | stringsObj
  | paramStr (tag : String)
  | resolverFn
  | sessionValue (id : Nat)
  | floatRange (lo hi : Float32)
  | floatCompanion
  | floatType
  | identityBijection
  | kType
  | kSerializer
  | sliderColors
  | sliderDefaults
  | inputTransCompanion
  | nonNegDoubleTrans
  | boxedFloat (v : Float32)
  | inlinedEditableSlider (idx : Nat)
  | fnRef (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap for `CellShapeConfigUiKt`. -/
structure CellShapeUserHeap where
  rememberedState : CellShapeUserExt := .uiState "RoundRectangle" 1 2
  rememberedCalls : Nat := 0
  delegatedInnerCalls : Nat := 0
  outerRecomposeCalls : Nat := 0
  innerRecomposeCalls : Nat := 0
  parsedFloat : Option Float32 := none
  deriving DecidableEq, Repr, Inhabited

abbrev CellShapeExt := ComposeExt CellShapeUserExt
abbrev CellShapeHeap := ComposeHeap CellShapeUserExt CellShapeUserHeap

private def cellShapeLam0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt.CellShapeConfigUi$lambda$0:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
private def cellShapeLam11Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt.CellShapeConfigUi$lambda$1$1:(FLandroidx/compose/runtime/Composer;I)Ljava/lang/String;"
private def cellShapeLam120Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt.CellShapeConfigUi$lambda$1$2$0:(Lkotlin/jvm/functions/Function1;F)Ljava/lang/String;"
private def cellShapeLam130Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt.CellShapeConfigUi$lambda$1$3$0:(Ljava/lang/String;)Ljava/lang/Float;"
private def cellShapeLam15Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt.CellShapeConfigUi$lambda$1$5:(FLandroidx/compose/runtime/Composer;I)Ljava/lang/String;"
private def cellShapeLam160Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt.CellShapeConfigUi$lambda$1$6$0:(Lkotlin/jvm/functions/Function1;F)Ljava/lang/String;"
private def cellShapeLam170Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt.CellShapeConfigUi$lambda$1$7$0:(Ljava/lang/String;)Ljava/lang/Float;"
private def cellShapeLam2Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt.CellShapeConfigUi$lambda$2:(Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUiState;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def cellShapeUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt", "rememberCellShapeConfigUiState" => some 4
  | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiState", "getCurrentShapeDropdownOption" => some 0
  | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiState", "getCurrentShapeConfigUiState" => some 0
  | "com/alexvanyo/composelife/ui/settings/CurrentShapeConfigUiState$RoundRectangleConfigUi",
      "getSizeFractionSessionValue" => some 0
  | "com/alexvanyo/composelife/ui/settings/CurrentShapeConfigUiState$RoundRectangleConfigUi",
      "getCornerFractionSessionValue" => some 0
  | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption_desktopKt", "get_values" => some 1
  | "kotlinx/collections/immutable/ExtensionsKt", "toImmutableList" => some 1
  | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getShape" => some 1
  | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getSizeFractionLabel" => some 1
  | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getCornerFractionLabel" => some 1
  | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "SizeFractionLabelAndValue" => some 2
  | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "CornerFractionLabelAndValue" => some 2
  | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "SizeFractionValue" => some 2
  | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "CornerFractionValue" => some 2
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
      "parameterizedStringResource" => some 3
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
      "parameterizedStringResolver" => some 2
  | "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt", "TextFieldDropdown" => some 8
  | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt", "EditableSlider" => some 23
  | "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt", "getIdentitySliderBijection" => some 1
  | "com/alexvanyo/composelife/ui/util/NonNegativeDoubleKt", "nonNegativeDouble" => some 1
  | "androidx/compose/ui/Alignment$Companion", "getCenterHorizontally" => some 0
  | "androidx/compose/foundation/layout/SizeKt", "height-3ABfNKs" => some 2
  | "androidx/compose/material3/SliderDefaults", "colors" => some 2
  | "kotlin/ranges/RangesKt", "rangeTo" => some 2
  | "kotlin/text/StringsKt", "toFloatOrNull" => some 1
  | "kotlinx/serialization/SerializersKt", "serializer" => some 1
  | "kotlin/jvm/internal/Reflection", "typeOf" => some 1
  | "kotlin/jvm/functions/Function1", "invoke" => some 1
  | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$1$1", "<init>" => some 1
  | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$5$1", "<init>" => some 1
  | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$9$1", "<init>" => some 1
  | "LambdaMetafactory", m =>
    if m == cellShapeLam11Sig || m == cellShapeLam130Sig || m == cellShapeLam15Sig || m == cellShapeLam170Sig then some 0
    else if m == cellShapeLam120Sig || m == cellShapeLam160Sig then some 1
    else if m == cellShapeLam2Sig then some 4
    else if m == cellShapeLam0Sig then some 5
    else none
  | _, _ => none

/-- Compose JVM hooks for `CellShapeConfigUiKt`. -/
def cellShapeHooks : Jvm.JvmHooks CellShapeExt CellShapeHeap :=
  mkComposeHooks
    (isSubtypeOf := fun sub sup =>
      sub == sup ||
      ((sub == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$1$1" ||
        sub == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$5$1" ||
        sub == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$9$1") &&
        (sup == "kotlin/reflect/KFunction" || sup == "kotlin/jvm/functions/Function1" ||
         sup == "kotlin/jvm/functions/Function2")) ||
      sup == "java/lang/Object")
    (userInstanceOf := fun u cls =>
      match u, cls with
      | .roundRectState _ _,
          "com/alexvanyo/composelife/ui/settings/CurrentShapeConfigUiState$RoundRectangleConfigUi" => true
      | _, _ => false)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .shapeOption _, "com/alexvanyo/composelife/ui/mobile/component/DropdownOption" => some (.ext (.user u))
      | .shapeOptionList, "java/lang/Iterable" => some (.ext (.user u))
      | .roundRectState _ _,
          "com/alexvanyo/composelife/ui/settings/CurrentShapeConfigUiState$RoundRectangleConfigUi" =>
        some (.ext (.user u))
      | .floatRange _ _, "kotlin/ranges/ClosedRange" => some (.ext (.user u))
      | .inputTransCompanion, "androidx/compose/foundation/text/input/InputTransformation"
      | .nonNegDoubleTrans, "androidx/compose/foundation/text/input/InputTransformation" => some (.ext (.user u))
      | .inlinedEditableSlider _, "kotlin/jvm/functions/Function2" => some (.ext (.user u))
      | _, _ => none)
    (userArity := cellShapeUserArity)
    (userGetStatic := fun st cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption", "Companion" =>
        some (.ext (.user .shapeCompanion))
      | "com/alexvanyo/composelife/ui/settings/resources/Strings", "INSTANCE" =>
        some (.ext (.user .stringsObj))
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable"
      | "com/alexvanyo/composelife/sessionvalue/SessionValue", "$stable" => some (.i32 0)
      | "kotlin/jvm/internal/FloatCompanionObject", "INSTANCE" => some (.ext (.user .floatCompanion))
      | "java/lang/Float", "TYPE" => some (.ext (.user .floatType))
      | "androidx/compose/material3/SliderDefaults", "INSTANCE" => some (.ext (.user .sliderDefaults))
      | "androidx/compose/foundation/text/input/InputTransformation", "Companion" =>
        some (.ext (.user .inputTransCompanion))
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$lambda$1$$inlined$EditableSlider$1",
          "INSTANCE" => some (.ext (.lambda "inlinedEditableSlider1" 0))
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$lambda$1$$inlined$EditableSlider$2",
          "INSTANCE" => some (.ext (.lambda "inlinedEditableSlider2" 0))
      | _, _ => st.jvmHeap.getStatic? cls field)
    (userInvokeSpecial := fun st cls method _ _ =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$1$1", "<init>"
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$5$1", "<init>"
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$9$1", "<init>" =>
        some (none, st.jvmHeap, st.heap)
      | _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/ui/Alignment$Companion", "getCenterHorizontally", [_] =>
        some (some (.ext (.alignment "CenterHorizontally")), st.jvmHeap, st.heap)
      | "androidx/compose/material3/SliderDefaults", "colors", [_, _, _] =>
        some (some (.ext (.user .sliderColors)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiState", "getCurrentShapeDropdownOption",
          [.ext (.user (.uiState optName _ _))] =>
        some (some (.ext (.user (.shapeOption optName))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiState", "getCurrentShapeConfigUiState",
          [.ext (.user (.uiState _ sId cId))] =>
        some (some (.ext (.user (.roundRectState sId cId))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/CurrentShapeConfigUiState$RoundRectangleConfigUi",
          "getSizeFractionSessionValue", [.ext (.user (.roundRectState sId _))] =>
        some (some (.ext (.user (.sessionValue sId))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/CurrentShapeConfigUiState$RoundRectangleConfigUi",
          "getCornerFractionSessionValue", [.ext (.user (.roundRectState _ cId))] =>
        some (some (.ext (.user (.sessionValue cId))), st.jvmHeap, st.heap)
      | "kotlin/jvm/functions/Function1", "invoke", [.ext (.user .resolverFn), .ext (.user (.paramStr tag))] =>
        some (some (.str tag), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt", "rememberCellShapeConfigUiState",
          [_, _, _, _] =>
        some (some (.ext (.user st.heap.user.rememberedState)), st.jvmHeap,
          { st.heap with user := { st.heap.user with rememberedCalls := st.heap.user.rememberedCalls + 1 } })
      | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption_desktopKt", "get_values", [_] =>
        some (some (.ext (.user .shapeOptionList)), st.jvmHeap, st.heap)
      | "kotlinx/collections/immutable/ExtensionsKt", "toImmutableList", [.ext (.user .shapeOptionList)] =>
        some (some (.ext (.user .shapeOptionImmList)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getShape", [_] =>
        some (some (.ext (.user (.paramStr "Shape"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getSizeFractionLabel", [_] =>
        some (some (.ext (.user (.paramStr "SizeFractionLabel"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getCornerFractionLabel", [_] =>
        some (some (.ext (.user (.paramStr "CornerFractionLabel"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "SizeFractionLabelAndValue",
          [_, .f32 _] =>
        some (some (.ext (.user (.paramStr "SizeFractionLabelAndValue"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "CornerFractionLabelAndValue",
          [_, .f32 _] =>
        some (some (.ext (.user (.paramStr "CornerFractionLabelAndValue"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "SizeFractionValue", [_, .f32 _] =>
        some (some (.ext (.user (.paramStr "SizeFractionValue"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "CornerFractionValue", [_, .f32 _] =>
        some (some (.ext (.user (.paramStr "CornerFractionValue"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
          "parameterizedStringResource", [.ext (.user (.paramStr tag)), _, _] =>
        some (some (.str tag), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
          "parameterizedStringResolver", [_, _] =>
        some (some (.ext (.user .resolverFn)), st.jvmHeap, st.heap)
      | "androidx/compose/foundation/layout/SizeKt", "height-3ABfNKs", [modVal, .f32 dp] =>
        match extractMods? modVal with
        | some ms => some (some (.ext (.modifier (ms ++ [.custom "heightDp" [toString dp.toBits]]))), st.jvmHeap, st.heap)
        | none => none
      | "kotlin/ranges/RangesKt", "rangeTo", [.f32 lo, .f32 hi] =>
        some (some (.ext (.user (.floatRange lo hi))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt", "getIdentitySliderBijection", [_] =>
        some (some (.ext (.user .identityBijection)), st.jvmHeap, st.heap)
      | "kotlin/jvm/internal/Reflection", "typeOf", [_] =>
        some (some (.ext (.user .kType)), st.jvmHeap, st.heap)
      | "kotlinx/serialization/SerializersKt", "serializer", [_] =>
        some (some (.ext (.user .kSerializer)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/util/NonNegativeDoubleKt", "nonNegativeDouble", [_] =>
        some (some (.ext (.user .nonNegDoubleTrans)), st.jvmHeap, st.heap)
      | "kotlin/text/StringsKt", "toFloatOrNull", [.str _] =>
        match st.heap.user.parsedFloat with
        | some f => some (some (.ext (.user (.boxedFloat f))), st.jvmHeap, st.heap)
        | none => some (some .null, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt", "TextFieldDropdown",
          [.str label, .ext (.user (.shapeOption optName)), .ext (.user .shapeOptionList), _, _, _, _, _] =>
        let props := [("label", label), ("currentValue", optName)]
        some (none, st.jvmHeap, emitNode st.heap (.custom "TextFieldDropdown" props [] []))
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt", "EditableSlider",
          [_, _, .str label, _, .ext (.user (.sessionValue sId)), _, .ext (.user (.floatRange _ _)),
           .ext (.user .identityBijection), _, _, _, _, _, _, _, _, _, _, .ext (.user .nonNegDoubleTrans), _, _, _, _] =>
        let props := [("label", label), ("sessionId", toString sId)]
        some (none, st.jvmHeap, emitNode st.heap (.custom "EditableSlider" props [] []))
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt", "CellShapeConfigUi", args =>
        if args.length == 5 then
          some (none, st.jvmHeap,
            { st.heap with user := { st.heap.user with delegatedInnerCalls := st.heap.user.delegatedInnerCalls + 1 } })
        else if args.length == 6 then
          some (none, st.jvmHeap,
            { st.heap with user := { st.heap.user with outerRecomposeCalls := st.heap.user.outerRecomposeCalls + 1 } })
        else none
      | _, _, _ => none)

/-- UI Theorem 1: Outer `CellShapeConfigUi` calls `rememberCellShapeConfigUiState` and delegates
    to the stateless `CellShapeConfigUi(cellShapeConfigUiState, modifier)`. -/
theorem cellShapeConfigUi_outer_delegates_equiv (mods : List ModAttr) :
    ∃ endSt,
      Jvm.runJvmRes cellShapeHooks 250 CellShapeConfigUiKt_CellShapeConfigUi_prog
        (initComposeState
          [ (0, .ext (.user .prefsHolder)),
            (1, .ext (.user .prefs)),
            (2, .ext (.modifier mods)),
            (3, .ext .composer),
            (4, .i32 0),
            (5, .i32 0) ]) =
        some (.unit, endSt) ∧
      endSt.heap.user.rememberedCalls = 1 ∧
      endSt.heap.user.delegatedInnerCalls = 1 :=
  ⟨_, rfl, rfl, rfl⟩

/-- UI Theorem 2: Stateless `CellShapeConfigUi` emits a `Column(mods)` containing:
    1. `TextFieldDropdown(label="Shape", currentValue=optName)`
    2. `Spacer(height = 16.dp)`
    3. `EditableSlider(label="SizeFractionLabel", sessionId=sId)`
    4. `EditableSlider(label="CornerFractionLabel", sessionId=cId)` -/
theorem cellShapeConfigUi_inner_ui_equiv
    (optName : String) (sId cId : Nat) (mods : List ModAttr) :
    ∃ endSt,
      Jvm.runJvmRes cellShapeHooks 1600 CellShapeConfigUiKt_CellShapeConfigUi_1_prog
        (initComposeState
          [ (0, .ext (.user (.uiState optName sId cId))),
            (1, .ext (.modifier mods)),
            (2, .ext .composer),
            (3, .i32 0),
            (4, .i32 0) ]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [ .layout "Column" mods
            [ .custom "TextFieldDropdown" [("label", "Shape"), ("currentValue", optName)] [] [],
              .spacer [.custom "heightDp" [toString (Jvm.i32ToFloat32 16).toBits]],
              .custom "EditableSlider" [("label", "SizeFractionLabel"), ("sessionId", toString sId)] [] [],
              .custom "EditableSlider" [("label", "CornerFractionLabel"), ("sessionId", toString cId)] [] [] ] ] :=
  runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

/-- Theorem 3: All 6 `EditableSlider` label/value/parser lambdas and both recompose lambdas. -/
theorem cellShapeConfigUi_lambdas_equiv (v : Float32) (txt : String) (parsed : Option Float32) :
    Jvm.runJvm cellShapeHooks 50 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1_1_prog
      (initComposeState [(0, .f32 v), (1, .ext .composer), (2, .i32 0)]) =
      some (.str "SizeFractionLabelAndValue") ∧
    Jvm.runJvm cellShapeHooks 25 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1_2_0_prog
      (initComposeState [(0, .ext (.user .resolverFn)), (1, .f32 v)]) =
      some (.str "SizeFractionValue") ∧
    Jvm.runJvm cellShapeHooks 25 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1_3_0_prog
      (initComposeState [(0, .str txt)] { user := { parsedFloat := parsed } }) =
      some (match parsed with | some f => .ext (.user (.boxedFloat f)) | none => .null) ∧
    Jvm.runJvm cellShapeHooks 50 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1_5_prog
      (initComposeState [(0, .f32 v), (1, .ext .composer), (2, .i32 0)]) =
      some (.str "CornerFractionLabelAndValue") ∧
    Jvm.runJvm cellShapeHooks 25 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1_6_0_prog
      (initComposeState [(0, .ext (.user .resolverFn)), (1, .f32 v)]) =
      some (.str "CornerFractionValue") ∧
    Jvm.runJvm cellShapeHooks 25 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1_7_0_prog
      (initComposeState [(0, .str txt)] { user := { parsedFloat := parsed } }) =
      some (match parsed with | some f => .ext (.user (.boxedFloat f)) | none => .null) ∧
    (∃ endSt,
      Jvm.runJvmRes cellShapeHooks 30 CellShapeConfigUiKt_CellShapeConfigUi_lambda_0_prog
        (initComposeState
          [(0, .ext (.user .prefsHolder)), (1, .ext (.user .prefs)), (2, .ext (.modifier [])),
           (3, .i32 0), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.outerRecomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes cellShapeHooks 30 CellShapeConfigUiKt_CellShapeConfigUi_lambda_2_prog
        (initComposeState
          [(0, .ext (.user (.uiState "RoundRectangle" 1 2))), (1, .ext (.modifier [])),
           (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.delegatedInnerCalls = 1) := by
  cases parsed <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

end UiSettings.KotlinJvmVerification

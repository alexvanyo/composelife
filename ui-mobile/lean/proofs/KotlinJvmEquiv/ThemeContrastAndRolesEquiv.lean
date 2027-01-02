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

import Jvm.Semantics
import Jvm.Tactics
import KotlinJvmBytecode
import M3ThemeSemantics
import M3ModifierSoundness
import ComposeLife.ExternalDeps.Material3

namespace UiMobile.KotlinJvmVerification

open UiMobile.KotlinJvmBytecode
open ComposeJvm.Display
open ComposeJvm.M3Theme
open ComposeLife.ExternalDeps.Material3

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

/-!
# Wave 7B: Fail-Closed `SoundThemeTrack` Role-Pairing & Desktop Exact WCAG 2.1 AA Proofs (`:ui-mobile`)

Executes the REAL lifted JVM bytecode for all text/surface/theme-emitting `:ui-mobile` composables
through `ComposeJvm.M3Theme.SoundThemeTrack` (`M3ModifierSoundness.lean`):
1. `ComposeLifeTheme` (`ThemeKt_ComposeLifeTheme_1_prog` -> `ThemeKt_ComposeLifeTheme_lambda_1_prog` ->
   `ComposeLifeTheme_colorScheme_prog` -> `Theme_nonAndroidKt_getLightColorScheme_prog` /
   `getDarkColorScheme_prog` -> `ColorSchemeKt.lightColorScheme$default` / `darkColorScheme$default` ->
   `MaterialThemeKt.MaterialTheme`),
2. `LabeledSwitch` (`LabeledSwitchKt_LabeledSwitch_prog`),
3. `LabeledSlider` (`LabeledSliderKt_LabeledSlider_1_prog` -> `stepsToTickFractions`, `toSlider`,
   `LabeledSliderKt_LabeledSlider_lambda_4_prog`, `ComposableSingletons` overlay),
4. `EditableSlider` (`EditableSliderKt_EditableSlider_lambda_3_prog` -> `TextField` ->
   `EditableSliderKt_EditableSlider_lambda_3_2_prog` + `lambda_3_3_prog`),
5. `TextFieldDropdown` (`TextFieldDropdownKt_TextFieldDropdown_prog` -> `lambda_4_2_prog`,
   `lambda_4_4_prog` -> `DropdownMenu` -> `lambda_4_4_0_1_prog` -> `DropdownMenuItem` ->
   `lambda_4_4_0_1_0_0_prog`, and `Decoration` -> `lambda_4_5_prog`),
6. `ListDetailPaneScaffold` (`ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog` ->
   `lambda_6_prog` -> two-pane `Surface(secondaryContainer)` + `CompositionLocalProvider(LocalBackgroundColor)`
   + `lambda_6_0_1_0_prog` + `lambda_6_0_1_0_0_prog` + divider `Canvas` handle contrast; AND single-pane
   `AnimatedContent` -> `lambda_6_2_prog` -> `lambda_6_2_0_prog` / `lambda_6_2_1_prog`,
   `LocalBackgroundColorKt_LocalBackgroundColor_1_invoke_prog`, and `graphicsLayer` alpha lambda).

Proves BOTH:
- **Cross-Platform M3 Role-Pairing Soundness**: holds universally for ANY `M3ColorSchemeModel`
  (covering Android Material You dynamic color), and
- **Desktop Exact WCAG 2.1 AA**: holds over `ComposeLifeTheme`'s real Light & Dark color schemes
  (`m3DefaultLightColorScheme` / `m3DefaultDarkColorScheme`, including tonal elevations `0..39`),
- **Fail-Closed Negative Witnesses**: executing real lifted bytecode with omitted `Surface`,
  `Modifier.drawBehind`, mismatched `Modifier.background(primary)`, non-opaque `Modifier.alpha` /
  `graphicsLayer { alpha = 0f }`, or unoccluded drawn `Box` sibling actively fails (`= false`).
-/

/-! ### Section 1: Fail-Closed `SoundThemeTrack` JVM Semantics (`UmTcr*` / `umTcr*`) -/

/-- Modifier operations tracked fail-closed through `SoundThemeTrack`. -/
private inductive UmTcrModOp where
  | background (role? : Option M3ColorRole) (color : UInt64)
  | drawTaint (reason : String)
  | alpha (isOpaque : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Apply a list of fail-closed modifier operations onto `SoundThemeTrack` (left-to-right). -/
private def umTcrApplyModOps (tr : SoundThemeTrack) : List UmTcrModOp → SoundThemeTrack
  | [] => tr
  | .background r? c :: rest => umTcrApplyModOps (tr.enterModifierBackground r? c) rest
  | .drawTaint reason :: rest => umTcrApplyModOps (tr.enterDrawModifier reason) rest
  | .alpha isOp :: rest => umTcrApplyModOps (tr.enterAlphaModifier isOp) rest

/-- Pop `n` modifier frames pushed by `umTcrApplyModOps`. -/
private def umTcrExitModOps (tr : SoundThemeTrack) : Nat → SoundThemeTrack
  | 0 => tr
  | n + 1 => umTcrExitModOps tr.exitFrame n

/-- Resolve a `UInt64` color passed on the JVM stack to the semantic `M3ColorRole` that produced it
    from `MaterialTheme.colorScheme` during bytecode execution (fails closed to `none` for any raw
    color never fetched from `ColorScheme`). -/
private def umTcrLookupColorRole (fetched : List (UInt64 × M3ColorRole)) (c : UInt64) :
    Option M3ColorRole :=
  match fetched with
  | [] => none
  | (c0, r) :: rest => if c == c0 then some r else umTcrLookupColorRole rest c

/-- Update `localBgRole` / `localBgColor` on the top active `SoundSurfaceFrame`. -/
private def umTcrSetLocalBg (tr : SoundThemeTrack) (r? : Option M3ColorRole) (c : UInt64) :
    SoundThemeTrack :=
  match tr.frames with
  | f :: rest =>
    { tr with frames := { f with localBgRole := r?, localBgColor := some c } :: rest }
  | [] => tr

/-- Minimal dropdown option model for `TextFieldDropdown` bytecode execution. -/
structure UmTcrDropdownOption where
  displayText : String
  deriving DecidableEq, Repr, Inhabited

/-- Domain extension values for `:ui-mobile` Wave 7B `SoundThemeTrack` proofs.
    Intentionally avoids `deriving DecidableEq` for fast kernel reduction. -/
private inductive UmTcrExt where
  | unitObj
  | composer
  | composerCompanion
  | composerEmpty
  | scopeUpdateScope
  | applier
  | compositionLocalMap
  | composeUiNodeCompanion
  | composeUiNodeSetter (name : String)
  | composeUiNodeConstructor
  | modifier (ops : List UmTcrModOp)
  | alignment (name : String)
  | arrangement (name : String)
  | measurePolicy (kind : String)
  | rowScope
  | columnScope
  | boxScope
  | interactionSource
  | boxedBool (v : Bool)
  | boxedI32 (v : UInt32)
  | boxedF32 (v : Float32)
  | boxedDp (v : Float32)
  | boxedColor (v : UInt64)
  | roleVal (v : UInt32)
  | themeSingleton
  | materialTheme
  | colorScheme (model : M3ColorSchemeModel)
  | providableLocal (name : String)
  | providedApplied (v : Bool)
  | providedLocalBg (color : UInt64)
  | closedFloatRange (lo hi : Float32)
  | identityBijection
  | sliderColors
  | sliderSingletons
  | focusRequester (id : Nat)
  | textFieldState (text : String)
  | textFieldLineLimits
  | imeActionCompanion
  | inputTransformation
  | editableSliderState (placeholder : String) (isError : Bool)
  | outlinedTextFieldDefaults
  | textFieldDecorator (labelLam : UmTcrExt) (contLam : UmTcrExt)
      (enabled : Bool) (isError : Bool) (colorsDefaulted : Bool)
  | dropdownOption (opt : UmTcrDropdownOption)
  | paramString (s : String)
  | optionList (opts : List UmTcrDropdownOption)
  | optionIterHandle
  | mutableExpanded
  | windowInsetsCompanion
  | windowInsets (name : String)
  | windowInsetsSidesCompanion
  | pointerIconCompanion
  | pointerIcon
  | orientation
  | anchoredDraggableCompanion
  | anchoredDraggableSaver
  | anchoredDraggableState
  | localNavOwnerSingleton
  | navOwner
  | navDispatcher
  | navHistoryFlow
  | navTransitionFlow
  | navHistory (isScaffold : Bool)
  | navInfo (isScaffold : Bool)
  | navTransitionIdle
  | navEventState
  | layoutTypesCompanion
  | layoutType (name : String)
  | sealedEnumObj
  | scaffoldSingletons
  | shape (dp : Float32)
  | stateBool (v : Bool)
  | stateF32 (v : Float32)
  | stateDp (v : Float32)
  | stateColor (v : UInt64)
  | stateNavHistory (isScaffold : Bool)
  | stateFn (fn : UmTcrExt)
  | graphicsLayerScope
  | lambdaVal (target : String) (caps : List (Jvm.JvmVal UmTcrExt))
  | composableLambda (target : String) (caps : List (Jvm.JvmVal UmTcrExt))
  | runLabeledSwitch (label : String) (checked enabled : Bool)
  | runLocalBgSurfaceLabeledSwitch (label : String) (checked enabled : Bool)
  | runListDetailPaneScaffoldSinglePane (listLabel detailLabel : String)
  deriving Inhabited

private abbrev UmTcrVal := Jvm.JvmVal UmTcrExt

/-- Domain heap embedding `SoundThemeTrack` directly inside JVM bytecode execution. -/
private structure UmTcrHeap where
  theme : SoundThemeTrack := default
  currentEnabled : Bool := true
  fetchedColorRoles : List (UInt64 × M3ColorRole) := []
  nodeModDepthStack : List Nat := []
  localThemeApplied : Bool := false
  installedScheme : Option M3ColorSchemeModel := none
  lastProvidedLocalBg : Option (Option M3ColorRole × UInt64) := none
  dividerHandleColor : Option UInt64 := none
  dividerHandleRole : Option (Option M3ColorRole) := none
  isDragged : Bool := false
  isHovered : Bool := false
  isPressed : Bool := false
  graphicsLayerAlpha : Option Float32 := none
  dropdownExpanded : Bool := true
  dropdownIterRem : List UmTcrDropdownOption := []
  navHistoryIsScaffold : Bool := false
  deferredCalls : List (Nat × List UmTcrVal × SoundThemeTrack) := []
  deriving Inhabited

private abbrev UmTcrState := Jvm.JvmState UmTcrExt UmTcrHeap

private def umTcrInitState (slots : List (Nat × UmTcrVal))
    (hp : UmTcrHeap := {}) (jh : Jvm.JvmHeap UmTcrExt := {}) : UmTcrState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def umTcrBeqRefExt : UmTcrExt → UmTcrExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

/-- Exact fail-closed equality for `kotlin/jvm/internal/Intrinsics.areEqual`.
    Returns `some true` iff the two values are equal, `some false` iff known unequal,
    and `none` (failing closed) for opaque/unmodeled reference comparisons. -/
private def umTcrValEq : UmTcrVal → UmTcrVal → Option Bool
  | .null, .null => some true
  | .null, _ | _, .null => some false
  | .i32 a, .i32 b => some (a == b)
  | .i64 a, .i64 b => some (a == b)
  | .f32 a, .f32 b => some (a == b)
  | .f64 a, .f64 b => some (a == b)
  | .bool a, .bool b => some (a == b)
  | .boxedBool a, .boxedBool b => some (a == b)
  | .boxedBool a, .ext (.boxedBool b) => some (a == b)
  | .ext (.boxedBool a), .boxedBool b => some (a == b)
  | .boxedInt a, .boxedInt b => some (a == b)
  | .boxedInt a, .ext (.boxedI32 b) => some (a == b)
  | .ext (.boxedI32 a), .boxedInt b => some (a == b)
  | .boxedLong a, .boxedLong b => some (a == b)
  | .str a, .str b => some (a == b)
  | .classRef a, .classRef b => some (a == b)
  | .heapRef a, .heapRef b => some (a == b)
  | .ext (.boxedBool a), .ext (.boxedBool b) => some (a == b)
  | .ext (.boxedI32 a), .ext (.boxedI32 b) => some (a == b)
  | .ext (.boxedF32 a), .ext (.boxedF32 b) => some (a == b)
  | .ext (.boxedDp a), .ext (.boxedDp b) => some (a == b)
  | .ext (.boxedColor a), .ext (.boxedColor b) => some (a == b)
  | .ext (.dropdownOption a), .ext (.dropdownOption b) => some (a == b)
  | .ext (.paramString a), .ext (.paramString b) => some (a == b)
  | .ext (.layoutType a), .ext (.layoutType b) => some (a == b)
  | .ext .unitObj, .ext .unitObj => some true
  | .ext .composerEmpty, .ext .composerEmpty => some true
  | .ext .composerEmpty, _ | _, .ext .composerEmpty => some false
  | _, _ => none

/-- Verified Material 3 `surfaceColorAtElevation(elevation)` tonal tint alpha bytes (`0..39`,
    covering standard M3 elevations `0.dp..12.dp`). Returns `none` (failing closed) for any
    excessive or unverified non-zero `tonalElevation`. -/
private def umTcrTonalElevAlpha? (dp : Float32) : Option Nat :=
  match dp.toBits with
  | 0 | 2147483648 => some 0      --  0.dp (0.0f / -0.0f): 0% tint
  | 1065353216     => some 13     --  1.dp (1.0f): 5.1% tint (a = 13 ≤ 39)
  | 1077936128     => some 21     --  3.dp (3.0f): 8.2% tint (a = 21 ≤ 39)
  | 1086324736     => some 28     --  6.dp (6.0f): 10.8% tint (a = 28 ≤ 39)
  | 1090519040     => some 30     --  8.dp (8.0f): 11.9% tint (a = 30 ≤ 39)
  | 1094713344     => some 35     -- 12.dp (12.0f): 13.5% tint (a = 35 ≤ 39)
  | _              => none

private def umTcrNextState (st : UmTcrState) (stk : List UmTcrVal)
    (hp : UmTcrHeap := st.heap) (jh : Jvm.JvmHeap UmTcrExt := st.jvmHeap) :
    Option UmTcrState ⊕ Option UmTcrVal :=
  .inl (some { st with pc := st.pc + 1, stack := stk, heap := hp, jvmHeap := jh })

/-- Single-pass validator for the exact 51-argument `$default` convention of Material 3
    `lightColorScheme`/`darkColorScheme`: 48 `Color` (`J`) slots, `mask1 = 0xFFFFFFFF`,
    `mask2 = 0xFFFF` (all 48 defaulted), and `handler = null`. -/
private def umTcrCheckDefaultColorSchemeArgs : Nat → List UmTcrVal → Bool
  | 0, [.i32 4294967295, .i32 65535, .null] => true
  | n + 1, .i64 _ :: rest => umTcrCheckDefaultColorSchemeArgs n rest
  | _, _ => false

private def umTcrPopN : Nat → List UmTcrVal → List UmTcrVal → Option (List UmTcrVal × List UmTcrVal)
  | 0, acc, stk => some (acc, stk)
  | n + 1, acc, v :: stk => umTcrPopN n (v :: acc) stk
  | _ + 1, _, [] => none

private def umTcrArgsToSlots : Nat → List UmTcrVal → List (Nat × UmTcrVal)
  | _, [] => []
  | idx, v :: rest => (idx, v) :: umTcrArgsToSlots (idx + 1) rest

/-- O(1) capture-count lookup by `LambdaMetafactory` descriptor UTF-8 byte length
    (avoids linear kernel `String.decEq` over 200-byte descriptor strings, per `SKILL.md`). -/
private def umTcrLambdaCapCount? (desc : String) : Option Nat :=
  match desc.utf8ByteSize with
  | 34 => some 0
  | 38 | 52 | 66 | 73 | 93 | 96 | 101 | 106 => some 1
  | 22 | 67 | 98 | 129 => some 2
  | 68 | 104 | 140 | 150 | 167 => some 3
  | 216 => some 4
  | 194 => some 5
  | 151 | 187 => some 6
  | 205 | 219 | 223 => some 7
  | 164 => if desc.toUTF8.get! 1 == 90 then some 8 else some 5
  | 184 | 359 => some 8
  | 280 => some 11
  | 426 | 434 => some 16
  | 654 => some 22
  | _ => none

private def umTcrIsSubtypeOf (subCls supCls : String) : Bool :=
  if subCls == supCls || supCls == "java/lang/Object" then true
  else match supCls with
  | "kotlin/reflect/KFunction" | "kotlin/jvm/functions/Function1" =>
    subCls == "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$EditableSlider$3$1$1"
  | "androidx/compose/ui/layout/MeasurePolicy" =>
    subCls == "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt$ListDetailPaneScaffold$lambda$6$$inlined$Layout$1"
  | "com/alexvanyo/composelife/ui/util/SealedEnumMeasurePolicy" =>
    subCls == "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1"
  | "com/alexvanyo/composelife/ui/util/TargetState" =>
    subCls == "com/alexvanyo/composelife/ui/util/TargetState$Single" ||
    subCls == "com/alexvanyo/composelife/ui/util/TargetState$InProgress"
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def umTcrCheckCast (cls : String) (v : UmTcrVal) : Option UmTcrVal :=
  match v with
  | .null => some .null
  | .heapRef addr => some (.heapRef addr)
  | .boxedBool _ => if cls == "java/lang/Boolean" || cls == "java/lang/Object" then some v else none
  | .boxedInt _ => if cls == "java/lang/Number" || cls == "java/lang/Integer" || cls == "java/lang/Object" then some v else none
  | .ext e =>
    if cls == "java/lang/Object" then some v
    else match e with
    | .composer => if cls == "androidx/compose/runtime/Composer" then some v else none
    | .modifier _ => if cls == "androidx/compose/ui/Modifier" then some v else none
    | .boxedColor _ => if cls == "androidx/compose/ui/graphics/Color" then some v else none
    | .shape _ => if cls == "androidx/compose/ui/graphics/Shape" then some v else none
    | .boxedDp _ => if cls == "androidx/compose/ui/unit/Dp" then some v else none
    | .rowScope => if cls == "androidx/compose/foundation/layout/RowScope" then some v else none
    | .columnScope => if cls == "androidx/compose/foundation/layout/ColumnScope" then some v else none
    | .boxScope => if cls == "androidx/compose/foundation/layout/BoxScope" then some v else none
    | .arrangement _ =>
      if cls == "androidx/compose/foundation/layout/Arrangement$Horizontal" then some v else none
    | .measurePolicy _ =>
      if cls == "androidx/compose/ui/layout/MeasurePolicy" then some v else none
    | .interactionSource =>
      if cls == "androidx/compose/foundation/interaction/InteractionSource" ||
         cls == "androidx/compose/foundation/interaction/MutableInteractionSource" then some v else none
    | .textFieldLineLimits =>
      if cls == "androidx/compose/foundation/text/input/TextFieldLineLimits" then some v else none
    | .anchoredDraggableState =>
      if cls == "androidx/compose/foundation/gestures/AnchoredDraggableState" then some v else none
    | .colorScheme _ => if cls == "androidx/compose/material3/ColorScheme" then some v else none
    | .providableLocal _ => if cls == "androidx/compose/runtime/CompositionLocal" then some v else none
    | .stateBool _ | .stateF32 _ | .stateDp _ | .stateColor _ | .stateNavHistory _ | .stateFn _ =>
      if cls == "androidx/compose/runtime/State" then some v else none
    | .mutableExpanded =>
      if cls == "androidx/compose/runtime/State" || cls == "androidx/compose/runtime/MutableState" then some v else none
    | .navHistory _ => if cls == "androidx/navigationevent/NavigationEventHistory" then some v else none
    | .navInfo _ => if cls == "androidx/navigationevent/NavigationEventInfo" then some v else none
    | .navTransitionIdle => if cls == "androidx/navigationevent/NavigationEventTransitionState" then some v else none
    | .themeSingleton => if cls == "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme" then some v else none
    | .dropdownOption _ => if cls == "com/alexvanyo/composelife/ui/mobile/component/DropdownOption" then some v else none
    | .layoutType _ => if cls == "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes" then some v else none
    | .sealedEnumObj => if cls == "com/livefront/sealedenum/SealedEnum" then some v else none
    | .boxedBool _ => if cls == "java/lang/Boolean" then some v else none
    | .boxedF32 _ => if cls == "java/lang/Number" || cls == "java/lang/Comparable" then some v else none
    | .boxedI32 _ => if cls == "java/lang/Number" then some v else none
    | .optionList _ => if cls == "java/lang/Iterable" || cls == "java/util/List" then some v else none
    | .closedFloatRange _ _ =>
      if cls == "kotlin/ranges/ClosedRange" || cls == "kotlin/ranges/ClosedFloatingPointRange" then some v else none
    | .lambdaVal _ _ =>
      if cls == "kotlin/jvm/functions/Function0" || cls == "kotlin/jvm/functions/Function1" ||
         cls == "kotlin/jvm/functions/Function2" || cls == "kotlin/jvm/functions/Function3" ||
         cls == "kotlin/jvm/functions/Function4" ||
         cls == "androidx/compose/foundation/text/input/KeyboardActionHandler" then some v else none
    | .composableLambda _ _ =>
      if cls == "kotlin/jvm/functions/Function2" || cls == "kotlin/jvm/functions/Function3" ||
         cls == "kotlin/jvm/functions/Function4" then some v else none
    | .runLabeledSwitch _ _ _ | .runLocalBgSurfaceLabeledSwitch _ _ _
    | .runListDetailPaneScaffoldSinglePane _ _ =>
      if cls == "kotlin/jvm/functions/Function2" then some v else none
    | _ => none
  | _ => none

private def umTcrCheckInstanceOf (cls : String) (v : UmTcrVal) : Bool :=
  match v with
  | .ext e =>
    match e with
    | .applier => cls == "androidx/compose/runtime/Applier" || cls == "java/lang/Object"
    | .navTransitionIdle =>
      cls == "androidx/navigationevent/NavigationEventTransitionState$Idle" || cls == "java/lang/Object"
    | .navInfo true =>
      cls == "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldNavigationEventInfo" ||
      cls == "java/lang/Object"
    | _ => cls == "java/lang/Object"
  | _ => false

private def umTcrResolveStatic (st : UmTcrState) (cls field _desc : String) : Option UmTcrVal :=
  match st.jvmHeap.getStatic? cls field with
  | some v => some v
  | none =>
    match field with
    | "$stable" => some (.i32 0)
    | "Horizontal" => some (.ext .orientation)
    | "LocalAppliedComposeLifeTheme" =>
      if cls == "com/alexvanyo/composelife/ui/mobile/ThemeKt" then
        some (.ext (.providableLocal "LocalAppliedComposeLifeTheme"))
      else none
    | "INSTANCE" =>
      match cls with
      | "kotlin/Unit" => some (.ext .unitObj)
      | "androidx/compose/foundation/layout/Arrangement" => some (.ext (.arrangement "INSTANCE"))
      | "androidx/compose/foundation/layout/RowScopeInstance" => some (.ext .rowScope)
      | "androidx/compose/foundation/layout/ColumnScopeInstance" => some (.ext .columnScope)
      | "androidx/compose/foundation/layout/BoxScopeInstance" => some (.ext .boxScope)
      | "androidx/compose/material3/MaterialTheme" => some (.ext .materialTheme)
      | "androidx/compose/material3/OutlinedTextFieldDefaults" => some (.ext .outlinedTextFieldDefaults)
      | "androidx/compose/foundation/text/input/TextFieldLineLimits$SingleLine" => some (.ext .textFieldLineLimits)
      | "androidx/navigationevent/NavigationEventTransitionState$Idle" => some (.ext .navTransitionIdle)
      | "androidx/navigationevent/compose/LocalNavigationEventDispatcherOwner" => some (.ext .localNavOwnerSingleton)
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme" => some (.ext .themeSingleton)
      | "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$LabeledSliderKt" =>
        some (.ext .sliderSingletons)
      | "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$ListDetailPaneScaffoldKt" =>
        some (.ext .scaffoldSingletons)
      | "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldNavigationEventInfo" =>
        some (.ext (.navInfo true))
      | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$StartInsets" =>
        some (.ext (.layoutType "StartInsets"))
      | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$EndInsets" =>
        some (.ext (.layoutType "EndInsets"))
      | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$List" =>
        some (.ext (.layoutType "List"))
      | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$Detail" =>
        some (.ext (.layoutType "Detail"))
      | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$Divider" =>
        some (.ext (.layoutType "Divider"))
      | _ => none
    | "Companion" =>
      match cls with
      | "androidx/compose/ui/Modifier" => some (.ext (.modifier []))
      | "androidx/compose/runtime/Composer" => some (.ext .composerCompanion)
      | "androidx/compose/ui/node/ComposeUiNode" => some (.ext .composeUiNodeCompanion)
      | "androidx/compose/ui/Alignment" => some (.ext (.alignment "Companion"))
      | "androidx/compose/ui/semantics/Role" => some (.ext (.roleVal 0))
      | "androidx/compose/ui/text/input/ImeAction" => some (.ext .imeActionCompanion)
      | "androidx/compose/foundation/layout/WindowInsets" => some (.ext .windowInsetsCompanion)
      | "androidx/compose/foundation/layout/WindowInsetsSides" => some (.ext .windowInsetsSidesCompanion)
      | "androidx/compose/ui/input/pointer/PointerIcon" => some (.ext .pointerIconCompanion)
      | "androidx/compose/foundation/gestures/AnchoredDraggableState" => some (.ext .anchoredDraggableCompanion)
      | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes" =>
        some (.ext .layoutTypesCompanion)
      | _ => none
    | _ => none

private structure UmTcrDispatcher where
  runGetLightColorScheme : List UmTcrVal → Jvm.JvmHeap UmTcrExt → UmTcrHeap →
    Option (Option UmTcrVal × Jvm.JvmHeap UmTcrExt × UmTcrHeap) := fun _ _ _ => none
  runGetDarkColorScheme : List UmTcrVal → Jvm.JvmHeap UmTcrExt → UmTcrHeap →
    Option (Option UmTcrVal × Jvm.JvmHeap UmTcrExt × UmTcrHeap) := fun _ _ _ => none
  runColorScheme : List UmTcrVal → Jvm.JvmHeap UmTcrExt → UmTcrHeap →
    Option (Option UmTcrVal × Jvm.JvmHeap UmTcrExt × UmTcrHeap) := fun _ _ _ => none
  runComposableFn : UmTcrExt → List UmTcrVal → Jvm.JvmHeap UmTcrExt → UmTcrHeap →
    Option (Jvm.JvmHeap UmTcrExt × UmTcrHeap) := fun _ _ _ _ => none
  runStepsToTickFractions : List UmTcrVal → Jvm.JvmHeap UmTcrExt → UmTcrHeap →
    Option (Option UmTcrVal × Jvm.JvmHeap UmTcrExt × UmTcrHeap) := fun _ _ _ => none
  runToSliderVal : List UmTcrVal → Jvm.JvmHeap UmTcrExt → UmTcrHeap →
    Option (Option UmTcrVal × Jvm.JvmHeap UmTcrExt × UmTcrHeap) := fun _ _ _ => none
  runToSliderRange : List UmTcrVal → Jvm.JvmHeap UmTcrExt → UmTcrHeap →
    Option (Option UmTcrVal × Jvm.JvmHeap UmTcrExt × UmTcrHeap) := fun _ _ _ => none

private def umTcrModOpsOf : UmTcrVal → Option (List UmTcrModOp)
  | .null => some []
  | .ext (.modifier ops) => some ops
  | _ => none

private def umTcrTypographyInitDesc : String :=
  "(Landroidx/compose/ui/text/TextStyle;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/ui/text/TextStyle;ILkotlin/jvm/internal/DefaultConstructorMarker;)V"

private def umTcrDecoratorDesc : String :=
  "(Landroidx/compose/foundation/text/input/TextFieldState;ZLandroidx/compose/foundation/text/input/TextFieldLineLimits;Landroidx/compose/foundation/text/input/OutputTransformation;Landroidx/compose/foundation/interaction/InteractionSource;Landroidx/compose/material3/TextFieldLabelPosition;Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;ZLandroidx/compose/material3/TextFieldColors;Landroidx/compose/foundation/layout/PaddingValues;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;III)Landroidx/compose/foundation/text/input/TextFieldDecorator;"

private def umTcrTextFieldDesc : String :=
  "(Landroidx/compose/foundation/text/input/TextFieldState;Landroidx/compose/ui/Modifier;ZZLandroidx/compose/ui/text/TextStyle;Landroidx/compose/material3/TextFieldLabelPosition;Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;ZLandroidx/compose/foundation/text/input/InputTransformation;Landroidx/compose/foundation/text/input/OutputTransformation;Landroidx/compose/foundation/text/KeyboardOptions;Landroidx/compose/foundation/text/input/KeyboardActionHandler;Landroidx/compose/foundation/text/input/TextFieldLineLimits;Lkotlin/jvm/functions/Function2;Landroidx/compose/foundation/ScrollState;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/TextFieldColors;Landroidx/compose/foundation/layout/PaddingValues;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/runtime/Composer;IIII)V"

private def umTcrDropdownMenuItemDesc : String :=
  "(Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;ZLandroidx/compose/material3/MenuItemColors;Landroidx/compose/foundation/layout/PaddingValues;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/runtime/Composer;II)V"

private def umTcrAnimatedContentDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function4;Ljava/util/Comparator;Landroidx/compose/animation/core/FiniteAnimationSpec;ZLkotlin/jvm/functions/Function1;Ljava/lang/String;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def umTcrSurfaceDesc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"

private def umTcrTextDesc : String :=
  "(Ljava/lang/String;Landroidx/compose/ui/Modifier;JLandroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/runtime/Composer;III)V"

private def umTcrMaterialThemeDesc : String :=
  "(Landroidx/compose/material3/ColorScheme;Landroidx/compose/material3/Shapes;Landroidx/compose/material3/Typography;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"

private def umTcrPlatformSliderDesc : String :=
  "(FLkotlin/jvm/functions/Function1;Lkotlin/ranges/ClosedFloatingPointRange;ILkotlin/jvm/functions/Function0;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/material3/SliderColors;Landroidx/compose/ui/Modifier;ZLandroidx/compose/runtime/Composer;II)V"

private def umTcrContainerDesc : String :=
  "(ZZLandroidx/compose/foundation/interaction/InteractionSource;Landroidx/compose/ui/Modifier;Landroidx/compose/material3/TextFieldColors;Landroidx/compose/ui/graphics/Shape;FFLandroidx/compose/runtime/Composer;II)V"

private def umTcrDropdownMenuDesc : String :=
  "(ZLkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;JLandroidx/compose/foundation/ScrollState;Landroidx/compose/ui/window/PopupProperties;Landroidx/compose/ui/graphics/Shape;JFFLandroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;III)V"

/-- Fast method-first `invokespecial` handler with exact `cls` and exact `desc` checks. -/
private def umTcrStepInvokeSpecial (st : UmTcrState) (cls method desc : String) :
    Option UmTcrState ⊕ Option UmTcrVal :=
  if method != "<init>" then .inr none
  else match cls with
  | "java/lang/Object" =>
    if desc == "()V" then
      match st.stack with | .heapRef _ :: rest => umTcrNextState st rest | _ => .inr none
    else .inr none
  | "androidx/compose/material3/Typography" =>
    if desc == umTcrTypographyInitDesc then
      match umTcrPopN 18 [] st.stack with
      | some (.heapRef _ :: _, rest) => umTcrNextState st rest
      | _ => .inr none
    else .inr none
  | "androidx/compose/foundation/text/KeyboardOptions" =>
    if desc == "(ILjava/lang/Boolean;IILandroidx/compose/ui/text/input/PlatformImeOptions;Ljava/lang/Boolean;Landroidx/compose/ui/text/intl/LocaleList;ILkotlin/jvm/internal/DefaultConstructorMarker;)V" then
      match umTcrPopN 10 [] st.stack with
      | some (.heapRef _ :: _, rest) => umTcrNextState st rest
      | _ => .inr none
    else .inr none
  | "androidx/compose/foundation/text/input/TextFieldState" =>
    if desc == "(Ljava/lang/String;JILkotlin/jvm/internal/DefaultConstructorMarker;)V" then
      match st.stack with
      | _ :: _ :: _ :: .str txt :: .heapRef addr :: rest =>
        umTcrNextState st rest st.heap (st.jvmHeap.writeField addr "text" (.str txt))
      | _ => .inr none
    else .inr none
  | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$EditableSlider$3$1$1" =>
    if desc == "(Ljava/lang/Object;)V" then
      match st.stack with | _ :: .heapRef _ :: rest => umTcrNextState st rest | _ => .inr none
    else .inr none
  | "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1" =>
    if desc == "(FLandroidx/compose/foundation/gestures/AnchoredDraggableState;)V" then
      match st.stack with | _ :: _ :: .heapRef _ :: rest => umTcrNextState st rest | _ => .inr none
    else .inr none
  | "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt$ListDetailPaneScaffold$lambda$6$$inlined$Layout$1" =>
    if desc == "(Lcom/livefront/sealedenum/SealedEnum;Lcom/alexvanyo/composelife/ui/util/SealedEnumMeasurePolicy;)V" then
      match st.stack with | _ :: _ :: .heapRef _ :: rest => umTcrNextState st rest | _ => .inr none
    else .inr none
  | "com/alexvanyo/composelife/ui/util/TargetState$Single" =>
    if desc == "(Ljava/lang/Object;)V" then
      match st.stack with
      | curV :: .heapRef addr :: rest =>
        umTcrNextState st rest st.heap (st.jvmHeap.writeField addr "current" curV)
      | _ => .inr none
    else .inr none
  | _ => .inr none

/-- Fast method-first `invokeinterface` handler with exact `cls` and exact `desc` checks. -/
private def umTcrStepInvokeInterface (disp : UmTcrDispatcher) (st : UmTcrState)
    (cls method desc : String) : Option UmTcrState ⊕ Option UmTcrVal :=
  match method, st.stack with
  | "startRestartGroup", .i32 _ :: .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then
      umTcrNextState st (.ext .composer :: rest)
    else .inr none
  | "endRestartGroup", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then
      umTcrNextState st (.ext .scopeUpdateScope :: rest)
    else .inr none
  | "startReplaceGroup", .i32 _ :: .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then umTcrNextState st rest else .inr none
  | "endReplaceGroup", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then umTcrNextState st rest else .inr none
  | "startReplaceableGroup", .i32 _ :: .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then umTcrNextState st rest else .inr none
  | "endReplaceableGroup", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then umTcrNextState st rest else .inr none
  | "startDefaults", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then umTcrNextState st rest else .inr none
  | "endDefaults", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then umTcrNextState st rest else .inr none
  | "getDefaultsInvalid", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then umTcrNextState st (.i32 0 :: rest) else .inr none
  | "changed", _ :: .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then
      umTcrNextState st (.i32 1 :: rest)
    else .inr none
  | "changedInstance", _ :: .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then
      umTcrNextState st (.i32 1 :: rest)
    else .inr none
  | "shouldExecute", .i32 _ :: .i32 _ :: .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then
      umTcrNextState st (.i32 1 :: rest)
    else .inr none
  | "skipToGroupEnd", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then umTcrNextState st rest else .inr none
  | "getInserting", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then umTcrNextState st (.i32 1 :: rest) else .inr none
  | "getApplier", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then
      umTcrNextState st (.ext .applier :: rest)
    else .inr none
  | "startNode", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then
      umTcrNextState st rest { st.heap with nodeModDepthStack := 0 :: st.heap.nodeModDepthStack }
    else .inr none
  | "startReusableNode", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then
      umTcrNextState st rest { st.heap with nodeModDepthStack := 0 :: st.heap.nodeModDepthStack }
    else .inr none
  | "createNode", _ :: .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then
      umTcrNextState st rest
    else .inr none
  | "useNode", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then umTcrNextState st rest else .inr none
  | "endNode", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then
      match st.heap.nodeModDepthStack with
      | d :: dRest =>
        umTcrNextState st rest
          { st.heap with theme := umTcrExitModOps st.heap.theme d, nodeModDepthStack := dRest }
      | [] => umTcrNextState st rest
    else .inr none
  | "getCurrentCompositionLocalMap", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then
      umTcrNextState st (.ext .compositionLocalMap :: rest)
    else .inr none
  | "rememberedValue", .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then
      umTcrNextState st (.ext .composerEmpty :: rest)
    else .inr none
  | "updateRememberedValue", _ :: .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then
      umTcrNextState st rest
    else .inr none
  | "consume", .ext (.providableLocal "LocalAppliedComposeLifeTheme") :: .ext .composer :: rest =>
    if cls == "androidx/compose/runtime/Composer" then
      umTcrNextState st (.ext (.boxedBool st.heap.localThemeApplied) :: rest)
    else .inr none
  | "updateScope", _ :: .ext .scopeUpdateScope :: rest =>
    if cls == "androidx/compose/runtime/ScopeUpdateScope" then
      umTcrNextState st rest
    else .inr none
  | "getValue", .ext s :: rest =>
    if cls == "androidx/compose/runtime/State" then
      match s with
      | .stateBool b => umTcrNextState st (.ext (.boxedBool b) :: rest)
      | .stateF32 f => umTcrNextState st (.ext (.boxedF32 f) :: rest)
      | .stateDp d => umTcrNextState st (.ext (.boxedDp d) :: rest)
      | .stateColor c => umTcrNextState st (.ext (.boxedColor c) :: rest)
      | .stateNavHistory b => umTcrNextState st (.ext (.navHistory b) :: rest)
      | .stateFn fn => umTcrNextState st (.ext fn :: rest)
      | .mutableExpanded => umTcrNextState st (.ext (.boxedBool st.heap.dropdownExpanded) :: rest)
      | _ => .inr none
    else .inr none
  | "getTextFieldState", .ext (.editableSliderState ph _) :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/EditableSliderState" &&
       desc == "()Landroidx/compose/foundation/text/input/TextFieldState;" then
      umTcrNextState st (.ext (.textFieldState ph) :: rest)
    else .inr none
  | "getPlaceholderText", .ext (.editableSliderState ph _) :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/EditableSliderState" &&
       desc == "()Ljava/lang/String;" then
      umTcrNextState st (.str ph :: rest)
    else .inr none
  | "isError", .ext (.editableSliderState _ err) :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/EditableSliderState" && desc == "()Z" then
      umTcrNextState st (.i32 (if err then 1 else 0) :: rest)
    else .inr none
  | "getDisplayText", .ext (.dropdownOption opt) :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/DropdownOption" &&
       desc == "()Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;" then
      umTcrNextState st (.ext (.paramString opt.displayText) :: rest)
    else .inr none
  | "getLeadingIcon", .ext (.dropdownOption _) :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/DropdownOption" &&
       desc == "()Lkotlin/jvm/functions/Function2;" then
      umTcrNextState st (.null :: rest)
    else .inr none
  | "iterator", .ext (.optionList opts) :: rest =>
    if cls == "java/lang/Iterable" then
      umTcrNextState st (.ext .optionIterHandle :: rest) { st.heap with dropdownIterRem := opts }
    else .inr none
  | "hasNext", .ext .optionIterHandle :: rest =>
    if cls == "java/util/Iterator" then
      umTcrNextState st (.i32 (if st.heap.dropdownIterRem.isEmpty then 0 else 1) :: rest)
    else .inr none
  | "next", .ext .optionIterHandle :: rest =>
    if cls == "java/util/Iterator" then
      match st.heap.dropdownIterRem with
      | o :: oRest =>
        umTcrNextState st (.ext (.dropdownOption o) :: rest) { st.heap with dropdownIterRem := oRest }
      | [] => .inr none
    else .inr none
  | "Decoration", .i32 _ :: .ext .composer :: .ext innerLam ::
      .ext (.textFieldDecorator lblLam contLam enabled isErr colorsDef) :: rest =>
    if cls == "androidx/compose/foundation/text/input/TextFieldDecorator" &&
       desc == "(Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" then
      let tr0 := st.heap.theme
      let prevEnabled := st.heap.currentEnabled
      let effEnabled := prevEnabled && enabled
      if !colorsDef then
        let trTaint := tr0.enterDrawModifier "custom OutlinedTextFieldDefaults colors"
        let hpTaint := { st.heap with theme := trTaint, currentEnabled := effEnabled }
        match disp.runComposableFn lblLam [.ext .composer, .i32 0] st.jvmHeap hpTaint with
        | some (jh1, hp1) =>
          match disp.runComposableFn contLam [.ext .composer, .i32 0] jh1 hp1 with
          | some (jh2, hp2) =>
            match disp.runComposableFn innerLam [.ext .composer, .i32 0] jh2 hp2 with
            | some (jh3, hp3) =>
              umTcrNextState st rest { hp3 with theme := hp3.theme.exitFrame, currentEnabled := prevEnabled } jh3
            | none => .inr none
          | none => .inr none
        | none => .inr none
      else
        let cur := tr0.currentFrame
        let lblRole : M3ColorRole := if isErr then .error else .onSurfaceVariant
        let lblFrame : SoundSurfaceFrame :=
          { cur with contentRole := lblRole, contentColor := tr0.scheme.colorOfRole lblRole }
        let hpLbl := { st.heap with theme := { tr0 with frames := lblFrame :: tr0.frames }, currentEnabled := effEnabled }
        match disp.runComposableFn lblLam [.ext .composer, .i32 0] st.jvmHeap hpLbl with
        | some (jh1, hp1) =>
          let hpAfterLbl := { hp1 with theme := hp1.theme.exitFrame }
          match disp.runComposableFn contLam [.ext .composer, .i32 0] jh1 hpAfterLbl with
          | some (jh2, hp2) =>
            match disp.runComposableFn innerLam [.ext .composer, .i32 0] jh2 hp2 with
            | some (jh3, hp3) => umTcrNextState st rest { hp3 with currentEnabled := prevEnabled } jh3
            | none => .inr none
          | none => .inr none
        | none => .inr none
    else .inr none
  | "getNavigationEventDispatcher", .ext .navOwner :: rest =>
    if cls == "androidx/navigationevent/NavigationEventDispatcherOwner" then
      umTcrNextState st (.ext .navDispatcher :: rest)
    else .inr none
  | "valueToSlider", .ext (.boxedF32 f) :: .ext .identityBijection :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/SliderBijection" &&
       desc == "(Ljava/lang/Comparable;)F" then
      umTcrNextState st (.f32 f :: rest)
    else .inr none
  | "getStart", .ext (.closedFloatRange lo _) :: rest =>
    if cls == "kotlin/ranges/ClosedRange" then
      umTcrNextState st (.ext (.boxedF32 lo) :: rest)
    else .inr none
  | "getEndInclusive", .ext (.closedFloatRange _ hi) :: rest =>
    if cls == "kotlin/ranges/ClosedRange" then
      umTcrNextState st (.ext (.boxedF32 hi) :: rest)
    else .inr none
  | "toPx-0680j_4", .f32 dp :: .ext .graphicsLayerScope :: rest =>
    if cls == "androidx/compose/ui/graphics/GraphicsLayerScope" then
      umTcrNextState st (.f32 dp :: rest)
    else .inr none
  | "setShadowElevation", .f32 _ :: .ext .graphicsLayerScope :: rest =>
    if cls == "androidx/compose/ui/graphics/GraphicsLayerScope" then umTcrNextState st rest else .inr none
  | "setTranslationX", .f32 _ :: .ext .graphicsLayerScope :: rest =>
    if cls == "androidx/compose/ui/graphics/GraphicsLayerScope" then umTcrNextState st rest else .inr none
  | "setAlpha", .f32 a :: .ext .graphicsLayerScope :: rest =>
    if cls == "androidx/compose/ui/graphics/GraphicsLayerScope" then
      let isOp := a == Float32.ofBits 1065353216
      umTcrNextState st rest
        { st.heap with graphicsLayerAlpha := some a, theme := st.heap.theme.enterAlphaModifier isOp }
    else .inr none
  | "setScaleX", .f32 _ :: .ext .graphicsLayerScope :: rest =>
    if cls == "androidx/compose/ui/graphics/GraphicsLayerScope" then umTcrNextState st rest else .inr none
  | "setScaleY", .f32 _ :: .ext .graphicsLayerScope :: rest =>
    if cls == "androidx/compose/ui/graphics/GraphicsLayerScope" then umTcrNextState st rest else .inr none
  | "setTransformOrigin-__ExYCQ", .i64 _ :: .ext .graphicsLayerScope :: rest =>
    if cls == "androidx/compose/ui/graphics/GraphicsLayerScope" then umTcrNextState st rest else .inr none
  | "setShape", _ :: .ext .graphicsLayerScope :: rest =>
    if cls == "androidx/compose/ui/graphics/GraphicsLayerScope" then
      umTcrNextState st rest
    else .inr none
  | "setClip", _ :: .ext .graphicsLayerScope :: rest =>
    if cls == "androidx/compose/ui/graphics/GraphicsLayerScope" then umTcrNextState st rest else .inr none
  | "invoke", chV :: compV :: .ext fn :: rest =>
    if cls == "kotlin/jvm/functions/Function2" then
      let chI32 := match chV with
        | .boxedInt n => .i32 n
        | .ext (.boxedI32 n) => .i32 n
        | v => v
      match disp.runComposableFn fn [compV, chI32] st.jvmHeap st.heap with
      | some (jh', hp') => umTcrNextState st (.ext .unitObj :: rest) hp' jh'
      | none => .inr none
    else .inr none
  | _, _ => .inr none

/-- Fast method-first `invokevirtual` handler with exact `cls` and exact `desc` checks. -/
private def umTcrStepInvokeVirtual (disp : UmTcrDispatcher) (st : UmTcrState)
    (cls method desc : String) : Option UmTcrState ⊕ Option UmTcrVal :=
  match method, st.stack with
  | "getEmpty", .ext .composerCompanion :: rest =>
    if cls == "androidx/compose/runtime/Composer$Companion" then
      umTcrNextState st (.ext .composerEmpty :: rest)
    else .inr none
  | "getConstructor", .ext .composeUiNodeCompanion :: rest =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
      umTcrNextState st (.ext .composeUiNodeConstructor :: rest)
    else .inr none
  | "getSetMeasurePolicy", .ext .composeUiNodeCompanion :: rest =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
      umTcrNextState st (.ext (.composeUiNodeSetter "measurePolicy") :: rest)
    else .inr none
  | "getSetResolvedCompositionLocals", .ext .composeUiNodeCompanion :: rest =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
      umTcrNextState st (.ext (.composeUiNodeSetter "locals") :: rest)
    else .inr none
  | "getSetCompositeKeyHash", .ext .composeUiNodeCompanion :: rest =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
      umTcrNextState st (.ext (.composeUiNodeSetter "keyHash") :: rest)
    else .inr none
  | "getSetModifier", .ext .composeUiNodeCompanion :: rest =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
      umTcrNextState st (.ext (.composeUiNodeSetter "modifier") :: rest)
    else .inr none
  | "getSetDensity", .ext .composeUiNodeCompanion :: rest =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
      umTcrNextState st (.ext (.composeUiNodeSetter "density") :: rest)
    else .inr none
  | "getSetLayoutDirection", .ext .composeUiNodeCompanion :: rest =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
      umTcrNextState st (.ext (.composeUiNodeSetter "layoutDirection") :: rest)
    else .inr none
  | "getSetViewConfiguration", .ext .composeUiNodeCompanion :: rest =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
      umTcrNextState st (.ext (.composeUiNodeSetter "viewConfiguration") :: rest)
    else .inr none
  | "getApplyOnDeactivatedNodeAssertion", .ext .composeUiNodeCompanion :: rest =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
      umTcrNextState st (.ext (.composeUiNodeSetter "deactivated") :: rest)
    else .inr none
  | "spacedBy-0680j_4", .f32 _ :: .ext (.arrangement _) :: rest =>
    if cls == "androidx/compose/foundation/layout/Arrangement" then
      umTcrNextState st (.ext (.arrangement "spacedBy") :: rest)
    else .inr none
  | "getTop", .ext (.arrangement _) :: rest =>
    if cls == "androidx/compose/foundation/layout/Arrangement" then
      umTcrNextState st (.ext (.arrangement "Top") :: rest)
    else .inr none
  | "getCenterVertically", .ext (.alignment _) :: rest =>
    if cls == "androidx/compose/ui/Alignment$Companion" then
      umTcrNextState st (.ext (.alignment "CenterVertically") :: rest)
    else .inr none
  | "getCenter", .ext (.alignment _) :: rest =>
    if cls == "androidx/compose/ui/Alignment$Companion" then
      umTcrNextState st (.ext (.alignment "Center") :: rest)
    else .inr none
  | "getStart", .ext (.alignment _) :: rest =>
    if cls == "androidx/compose/ui/Alignment$Companion" then
      umTcrNextState st (.ext (.alignment "Start") :: rest)
    else .inr none
  | "getTopStart", .ext (.alignment _) :: rest =>
    if cls == "androidx/compose/ui/Alignment$Companion" then
      umTcrNextState st (.ext (.alignment "TopStart") :: rest)
    else .inr none
  | "getSwitch-o7Vup1c", .ext (.roleVal _) :: rest =>
    if cls == "androidx/compose/ui/semantics/Role$Companion" then
      umTcrNextState st (.i32 3 :: rest)
    else .inr none
  | "getDone-eUduSuo", .ext .imeActionCompanion :: rest =>
    if cls == "androidx/compose/ui/text/input/ImeAction$Companion" then
      umTcrNextState st (.i32 7 :: rest)
    else .inr none
  | "getEnd-JoeWqyM", .ext .windowInsetsSidesCompanion :: rest
  | "getHorizontal-JoeWqyM", .ext .windowInsetsSidesCompanion :: rest
  | "getStart-JoeWqyM", .ext .windowInsetsSidesCompanion :: rest
  | "getVertical-JoeWqyM", .ext .windowInsetsSidesCompanion :: rest =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsSides$Companion" then
      umTcrNextState st (.i32 1 :: rest)
    else .inr none
  | "getHand", .ext .pointerIconCompanion :: rest =>
    if cls == "androidx/compose/ui/input/pointer/PointerIcon$Companion" then
      umTcrNextState st (.ext .pointerIcon :: rest)
    else .inr none
  | "Saver", .ext .anchoredDraggableCompanion :: rest =>
    if cls == "androidx/compose/foundation/gestures/AnchoredDraggableState$Companion" then
      umTcrNextState st (.ext .anchoredDraggableSaver :: rest)
    else .inr none
  | "colors", .i32 _ :: .ext .composer :: _ :: rest =>
    if cls == "androidx/compose/material3/SliderDefaults" &&
       desc == "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/SliderColors;" then
      umTcrNextState st (.ext .sliderColors :: rest)
    else .inr none
  | "getLambda$1992538633$ComposeLife_ui_mobile", .ext .sliderSingletons :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$LabeledSliderKt" &&
       desc == "()Lkotlin/jvm/functions/Function2;" then
      umTcrNextState st (.ext (.composableLambda "LabeledSlider$overlay" []) :: rest)
    else .inr none
  | "getLambda$-1041211975$ComposeLife_ui_mobile", .ext .scaffoldSingletons :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$ListDetailPaneScaffoldKt" &&
       desc == "()Lkotlin/jvm/functions/Function4;" then
      umTcrNextState st (.ext (.composableLambda "ListDetailPaneScaffold$transitionSpec" []) :: rest)
    else .inr none
  | "getColorScheme", .i32 _ :: .ext .composer :: .ext .materialTheme :: rest =>
    if cls == "androidx/compose/material3/MaterialTheme" &&
       desc == "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" then
      umTcrNextState st (.ext (.colorScheme st.heap.theme.scheme) :: rest)
    else .inr none
  | "getSecondaryContainer-0d7_KjU", .ext (.colorScheme s) :: rest =>
    if cls == "androidx/compose/material3/ColorScheme" && desc == "()J" then
      umTcrNextState st (.i64 s.secondaryContainer :: rest)
        { st.heap with fetchedColorRoles := (s.secondaryContainer, .secondaryContainer) :: st.heap.fetchedColorRoles }
    else .inr none
  | "getOnSurface-0d7_KjU", .ext (.colorScheme s) :: rest =>
    if cls == "androidx/compose/material3/ColorScheme" && desc == "()J" then
      umTcrNextState st (.i64 s.onSurface :: rest)
        { st.heap with fetchedColorRoles := (s.onSurface, .onSurface) :: st.heap.fetchedColorRoles }
    else .inr none
  | "getOutline-0d7_KjU", .ext (.colorScheme s) :: rest =>
    if cls == "androidx/compose/material3/ColorScheme" && desc == "()J" then
      umTcrNextState st (.i64 s.outline :: rest)
        { st.heap with fetchedColorRoles := (s.outline, .outline) :: st.heap.fetchedColorRoles }
    else .inr none
  | "getSurface-0d7_KjU", .ext (.colorScheme s) :: rest =>
    if cls == "androidx/compose/material3/ColorScheme" && desc == "()J" then
      umTcrNextState st (.i64 s.surface :: rest)
        { st.heap with fetchedColorRoles := (s.surface, .surface) :: st.heap.fetchedColorRoles }
    else .inr none
  | "colorScheme", chV :: compV :: darkV :: recvV :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme" &&
       desc == "(ZLandroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" then
      match disp.runColorScheme [recvV, darkV, compV, chV] st.jvmHeap st.heap with
      | some (some retV, jh', hp') => umTcrNextState st (retV :: rest) hp' jh'
      | _ => .inr none
    else .inr none
  | "provides", valV :: .ext (.providableLocal nm) :: rest =>
    if cls == "androidx/compose/runtime/ProvidableCompositionLocal" &&
       desc == "(Ljava/lang/Object;)Landroidx/compose/runtime/ProvidedValue;" then
      match nm, valV with
      | "LocalAppliedComposeLifeTheme", .boxedBool b
      | "LocalAppliedComposeLifeTheme", .ext (.boxedBool b) =>
        umTcrNextState st (.ext (.providedApplied b) :: rest)
      | "LocalBackgroundColor", .ext (.boxedColor c) =>
        umTcrNextState st (.ext (.providedLocalBg c) :: rest)
      | _, _ => .inr none
    else .inr none
  | "decorator", stk =>
    if cls == "androidx/compose/material3/OutlinedTextFieldDefaults" &&
       desc == umTcrDecoratorDesc then
      match umTcrPopN 22 [] stk with
      | some ([.ext .outlinedTextFieldDefaults, _, .i32 enabledI, _, _, _, _, .ext lblLam, _, _, _, _, _, _, .i32 isErrI, _, _, .ext contLam, .ext .composer, _, _, .i32 defMask], rest) =>
        let effEnabled := enabledI != 0
        let effIsErr := if (defMask &&& 8192) != 0 then false else (isErrI != 0)
        let colorsDef := (defMask &&& 16384) != 0
        umTcrNextState st (.ext (.textFieldDecorator lblLam contLam effEnabled effIsErr colorsDef) :: rest)
      | _ => .inr none
    else .inr none
  | "Container-4EFweAY", stk =>
    if cls == "androidx/compose/material3/OutlinedTextFieldDefaults" &&
       desc == umTcrContainerDesc then
      match umTcrPopN 12 [] stk with
      | some ([.ext .outlinedTextFieldDefaults, _, _, _, _, _, _, _, _, .ext .composer, _, .i32 defMask], rest) =>
        if (defMask &&& 16) != 0 then
          umTcrNextState st rest
        else
          .inr none
      | _ => .inr none
    else .inr none
  | "getCurrent", .i32 _ :: .ext .composer :: .ext .localNavOwnerSingleton :: rest =>
    if cls == "androidx/navigationevent/compose/LocalNavigationEventDispatcherOwner" then
      umTcrNextState st (.ext .navOwner :: rest)
    else .inr none
  | "getHistory", .ext .navDispatcher :: rest =>
    if cls == "androidx/navigationevent/NavigationEventDispatcher" then
      umTcrNextState st (.ext .navHistoryFlow :: rest)
    else .inr none
  | "getTransitionState", .ext .navDispatcher :: rest =>
    if cls == "androidx/navigationevent/NavigationEventDispatcher" then
      umTcrNextState st (.ext .navTransitionFlow :: rest)
    else .inr none
  | "getCurrentIndex", .ext (.navHistory _) :: rest =>
    if cls == "androidx/navigationevent/NavigationEventHistory" then
      umTcrNextState st (.i32 0 :: rest)
    else .inr none
  | "getMergedHistory", .ext (.navHistory b) :: rest =>
    if cls == "androidx/navigationevent/NavigationEventHistory" then
      umTcrNextState st (.ext (.navInfo b) :: rest)
    else .inr none
  | "booleanValue", valV :: rest =>
    if cls == "java/lang/Boolean" then
      match valV with
      | .boxedBool b | .ext (.boxedBool b) => umTcrNextState st (.i32 (if b then 1 else 0) :: rest)
      | _ => .inr none
    else .inr none
  | _, _ => .inr none

/-- Fast method-first `invokestatic` handler with exact `cls` and exact `desc` checks on EVERY
    domain, Material 3, modifier, and first-party project hook (delegating Compose compiler
    bookkeeping to `Jvm.composeStdStaticStep` after intercepting `Updater.set-impl`). -/
private def umTcrStepInvokeStatic (disp : UmTcrDispatcher) (st : UmTcrState)
    (cls method desc : String) : Option UmTcrState ⊕ Option UmTcrVal :=
  if method == "set-impl" then
    if cls == "androidx/compose/runtime/Updater" &&
       desc == "(Landroidx/compose/runtime/Composer;Ljava/lang/Object;Lkotlin/jvm/functions/Function2;)V" then
      match st.stack with
      | setterV :: valV :: _comp :: rest =>
        match setterV, valV with
        | .ext (.composeUiNodeSetter "modifier"), .ext (.modifier ops) =>
          let tr' := umTcrApplyModOps st.heap.theme ops
          let stack' := match st.heap.nodeModDepthStack with
            | d :: dRest => (d + ops.length) :: dRest
            | [] => [ops.length]
          umTcrNextState st rest { st.heap with theme := tr', nodeModDepthStack := stack' }
        | _, _ => umTcrNextState st rest
      | _ => .inr none
    else .inr none
  else match Jvm.composeStdStaticStep st method with
  | some r => r
  | none =>
  match method, st.stack with
  | "checkNotNullParameter", _ :: obj :: rest =>
    if cls == "kotlin/jvm/internal/Intrinsics" && desc == "(Ljava/lang/Object;Ljava/lang/String;)V" then
      if obj.isNull then .inr none else umTcrNextState st rest
    else .inr none
  | "areEqual", v2 :: v1 :: rest =>
    if cls == "kotlin/jvm/internal/Intrinsics" &&
       desc == "(Ljava/lang/Object;Ljava/lang/Object;)Z" then
      match umTcrValEq v1 v2 with
      | some eq => umTcrNextState st (.i32 (if eq then 1 else 0) :: rest)
      | none => .inr none
    else if cls == "kotlin/jvm/internal/Intrinsics" &&
       desc == "(Ljava/lang/Float;F)Z" then
      match v1, v2 with
      | .null, .f32 _ => umTcrNextState st (.i32 0 :: rest)
      | .ext (.boxedF32 a), .f32 b => umTcrNextState st (.i32 (if a == b then 1 else 0) :: rest)
      | _, _ => .inr none
    else if cls == "kotlin/jvm/internal/Intrinsics" &&
       desc == "(FLjava/lang/Float;)Z" then
      match v1, v2 with
      | .f32 _, .null => umTcrNextState st (.i32 0 :: rest)
      | .f32 a, .ext (.boxedF32 b) => umTcrNextState st (.i32 (if a == b then 1 else 0) :: rest)
      | _, _ => .inr none
    else .inr none
  | "valueOf", v :: rest =>
    if cls == "java/lang/Boolean" then
      match v with | .i32 x => umTcrNextState st (.ext (.boxedBool (x != 0)) :: rest) | _ => .inr none
    else if cls == "java/lang/Integer" then
      match v with | .i32 x => umTcrNextState st (.ext (.boxedI32 x) :: rest) | _ => .inr none
    else .inr none
  | "hashCode", .i64 x :: rest =>
    if cls == "java/lang/Long" then
      umTcrNextState st (.i32 ((x ^^^ (x >>> 32)).toUInt32) :: rest)
    else .inr none
  | "box-impl", v :: rest =>
    if cls == "androidx/compose/ui/graphics/Color" then
      match v with | .i64 c => umTcrNextState st (.ext (.boxedColor c) :: rest) | _ => .inr none
    else if cls == "androidx/compose/ui/semantics/Role" then
      match v with | .i32 r => umTcrNextState st (.ext (.roleVal r) :: rest) | _ => .inr none
    else .inr none
  | "RoundedCornerShape-0680j_4", .f32 dp :: rest =>
    if cls == "androidx/compose/foundation/shape/RoundedCornerShapeKt" then
      umTcrNextState st (.ext (.shape dp) :: rest)
    else .inr none
  | "TransformOrigin", .f32 py :: .f32 px :: rest =>
    if cls == "androidx/compose/ui/graphics/TransformOriginKt" then
      umTcrNextState st (.i64 ((px.toBits.toUInt64 <<< 32) ||| py.toBits.toUInt64) :: rest)
    else .inr none
  | "rememberComposableLambda", .i32 _ :: .ext .composer :: .ext (.lambdaVal target caps) :: _ :: _ :: rest =>
    if cls == "androidx/compose/runtime/internal/ComposableLambdaKt" then
      umTcrNextState st (.ext (.composableLambda target caps) :: rest)
    else .inr none
  | "composableLambdaInstance", .ext (.lambdaVal target caps) :: _ :: _ :: rest =>
    if cls == "androidx/compose/runtime/internal/ComposableLambdaKt" then
      umTcrNextState st (.ext (.composableLambda target caps) :: rest)
    else .inr none
  | "movableContentOf", fnV :: rest =>
    if cls == "androidx/compose/runtime/MovableContentKt" then
      umTcrNextState st (fnV :: rest)
    else .inr none
  | "rememberUpdatedState", .i32 _ :: .ext .composer :: .ext fn :: rest =>
    if cls == "androidx/compose/runtime/SnapshotStateKt" then
      umTcrNextState st (.ext (.stateFn fn) :: rest)
    else .inr none
  | "mutableStateOf$default", _ :: _ :: _ :: _ :: rest =>
    if cls == "androidx/compose/runtime/SnapshotStateKt" then
      umTcrNextState st (.ext .mutableExpanded :: rest)
    else .inr none
  | "collectAsState", _ :: _ :: .ext .composer :: _ :: _ :: .ext .navHistoryFlow :: rest =>
    if cls == "androidx/compose/runtime/SnapshotStateKt" &&
       desc == "(Lkotlinx/coroutines/flow/StateFlow;Lkotlin/coroutines/CoroutineContext;Landroidx/compose/runtime/SnapshotMutationPolicy;Landroidx/compose/runtime/Composer;II)Landroidx/compose/runtime/State;" then
      umTcrNextState st (.ext (.stateNavHistory st.heap.navHistoryIsScaffold) :: rest)
    else .inr none
  | "rememberSaveable", _ :: .ext .composer :: _ :: _ :: _ :: rest =>
    if cls == "androidx/compose/runtime/saveable/RememberSaveableKt" &&
       desc == "([Ljava/lang/Object;Landroidx/compose/runtime/saveable/Saver;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Ljava/lang/Object;" then
      umTcrNextState st (.ext .anchoredDraggableState :: rest)
    else .inr none
  | "MutableInteractionSource", rest =>
    if cls == "androidx/compose/foundation/interaction/InteractionSourceKt" &&
       desc == "()Landroidx/compose/foundation/interaction/MutableInteractionSource;" then
      umTcrNextState st (.ext .interactionSource :: rest)
    else .inr none
  | "collectIsDraggedAsState", _ :: .ext .composer :: _ :: rest =>
    if cls == "androidx/compose/foundation/interaction/DragInteractionKt" &&
       desc == "(Landroidx/compose/foundation/interaction/InteractionSource;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;" then
      umTcrNextState st (.ext (.stateBool st.heap.isDragged) :: rest)
    else .inr none
  | "collectIsHoveredAsState", _ :: .ext .composer :: _ :: rest =>
    if cls == "androidx/compose/foundation/interaction/HoverInteractionKt" &&
       desc == "(Landroidx/compose/foundation/interaction/InteractionSource;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;" then
      umTcrNextState st (.ext (.stateBool st.heap.isHovered) :: rest)
    else .inr none
  | "collectIsPressedAsState", _ :: .ext .composer :: _ :: rest =>
    if cls == "androidx/compose/foundation/interaction/PressInteractionKt" &&
       desc == "(Landroidx/compose/foundation/interaction/InteractionSource;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;" then
      umTcrNextState st (.ext (.stateBool st.heap.isPressed) :: rest)
    else .inr none
  | "animateDpAsState-AjpBEmI", _ :: _ :: .ext .composer :: _ :: _ :: _ :: .f32 dp :: rest =>
    if cls == "androidx/compose/animation/core/AnimateAsStateKt" &&
       desc == "(FLandroidx/compose/animation/core/AnimationSpec;Ljava/lang/String;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;II)Landroidx/compose/runtime/State;" then
      umTcrNextState st (.ext (.stateDp dp) :: rest)
    else .inr none
  | "animateColorAsState-euL9pac", _ :: _ :: .ext .composer :: _ :: _ :: _ :: .i64 c :: rest =>
    if cls == "androidx/compose/animation/SingleValueAnimationKt" &&
       desc == "(JLandroidx/compose/animation/core/AnimationSpec;Ljava/lang/String;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;II)Landroidx/compose/runtime/State;" then
      let r? := umTcrLookupColorRole st.heap.fetchedColorRoles c
      umTcrNextState st (.ext (.stateColor c) :: rest)
        { st.heap with dividerHandleColor := some c, dividerHandleRole := some r? }
    else .inr none
  | "rememberNavigationEventState", _ :: _ :: .ext .composer :: _ :: _ :: _ :: rest =>
    if cls == "androidx/navigationevent/compose/RememberNavigationEventStateKt" &&
       desc == "(Landroidx/navigationevent/NavigationEventInfo;Ljava/util/List;Ljava/util/List;Landroidx/compose/runtime/Composer;II)Landroidx/navigationevent/compose/NavigationEventState;" then
      umTcrNextState st (.ext .navEventState :: rest)
    else .inr none
  | "NavigationBackHandler", _ :: _ :: .ext .composer :: _ :: _ :: _ :: _ :: rest =>
    if cls == "androidx/navigationevent/compose/NavigationEventHandlerKt" &&
       desc == "(Landroidx/navigationevent/compose/NavigationEventState;ZLkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)V" then
      umTcrNextState st rest
    else .inr none
  | "getOrNull", .i32 _ :: infoV :: rest =>
    if cls == "kotlin/collections/CollectionsKt" then
      umTcrNextState st (infoV :: rest)
    else .inr none
  | "parameterizedStringResource", _ :: .ext .composer :: .ext (.paramString s) :: rest =>
    if cls == "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" &&
       desc == "(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Landroidx/compose/runtime/Composer;I)Ljava/lang/String;" then
      umTcrNextState st (.str s :: rest)
    else .inr none
  -- Modifiers (benign ones preserve `UmTcrModOp` list; background/draw/alpha append fail-closed ops!)
  | "toggleable-O2vRcR0", _ :: _ :: _ :: _ :: _ :: _ :: m :: rest =>
    if cls == "androidx/compose/foundation/selection/ToggleableKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "clearAndSetSemantics", _ :: m :: rest =>
    if cls == "androidx/compose/ui/semantics/SemanticsModifierKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "weight$default", _ :: _ :: _ :: _ :: m :: scopeV :: rest =>
    match scopeV with
    | .ext .rowScope =>
      if cls == "androidx/compose/foundation/layout/RowScope" then
        umTcrNextState st (m :: rest)
      else .inr none
    | .ext .columnScope =>
      if cls == "androidx/compose/foundation/layout/ColumnScope" then
        umTcrNextState st (m :: rest)
      else .inr none
    | _ => .inr none
  | "fillMaxWidth$default", _ :: _ :: _ :: m :: rest =>
    if cls == "androidx/compose/foundation/layout/SizeKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "fillMaxHeight$default", _ :: _ :: _ :: m :: rest =>
    if cls == "androidx/compose/foundation/layout/SizeKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "fillMaxSize$default", _ :: _ :: _ :: m :: rest =>
    if cls == "androidx/compose/foundation/layout/SizeKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "size-3ABfNKs", _ :: m :: rest =>
    if cls == "androidx/compose/foundation/layout/SizeKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "height-3ABfNKs", _ :: m :: rest =>
    if cls == "androidx/compose/foundation/layout/SizeKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "padding-qDBjuR0", _ :: _ :: _ :: _ :: m :: rest =>
    if cls == "androidx/compose/foundation/layout/PaddingKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "padding-qDBjuR0$default", _ :: _ :: _ :: _ :: _ :: _ :: m :: rest =>
    if cls == "androidx/compose/foundation/layout/PaddingKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "padding-VpY3zN4$default", _ :: _ :: _ :: _ :: m :: rest =>
    if cls == "androidx/compose/foundation/layout/PaddingKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "clickable-oSLSa3U$default", _ :: _ :: _ :: _ :: _ :: _ :: _ :: m :: rest =>
    if cls == "androidx/compose/foundation/ClickableKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "focusRequester", _ :: m :: rest =>
    if cls == "androidx/compose/ui/focus/FocusRequesterModifierKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "onFocusChanged", _ :: m :: rest =>
    if cls == "androidx/compose/ui/focus/FocusChangedModifierKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "progressSemantics", _ :: _ :: _ :: m :: rest =>
    if cls == "androidx/compose/foundation/ProgressSemanticsKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "hoverable$default", _ :: _ :: _ :: _ :: m :: rest =>
    if cls == "androidx/compose/foundation/HoverableKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "anchoredDraggable$default", _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: m :: rest =>
    if cls == "androidx/compose/foundation/gestures/AnchoredDraggableKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "pointerHoverIcon$default", _ :: _ :: _ :: _ :: m :: rest =>
    if cls == "androidx/compose/ui/input/pointer/PointerIconKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "layoutId", _ :: m :: rest =>
    if cls == "androidx/compose/ui/layout/LayoutIdKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "getSafeDrawing", _ :: .ext .composer :: .ext .windowInsetsCompanion :: rest =>
    if cls == "androidx/compose/foundation/layout/WindowInsets_notMobileKt" then
      umTcrNextState st (.ext (.windowInsets "safeDrawing") :: rest)
    else .inr none
  | "only-bOOhFvg", _ :: wi :: rest =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsKt" then
      umTcrNextState st (wi :: rest)
    else .inr none
  | "consumeWindowInsets", _ :: m :: rest =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsPaddingKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "windowInsetsPadding", _ :: m :: rest =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsPaddingKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  | "windowInsetsStartWidth", _ :: m :: rest
  | "windowInsetsEndWidth", _ :: m :: rest
  | "windowInsetsTopHeight", _ :: m :: rest
  | "windowInsetsBottomHeight", _ :: m :: rest =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsSizeKt" then
      umTcrNextState st (m :: rest)
    else .inr none
  -- Fail-closed background / draw / alpha modifiers!
  | "background-bw27NRU", _shape :: .i64 c :: .ext (.modifier ops) :: rest =>
    if cls == "androidx/compose/foundation/BackgroundKt" &&
       desc == "(Landroidx/compose/ui/Modifier;JLandroidx/compose/ui/graphics/Shape;)Landroidx/compose/ui/Modifier;" then
      let r? := umTcrLookupColorRole st.heap.fetchedColorRoles c
      umTcrNextState st (.ext (.modifier (ops ++ [.background r? c])) :: rest)
    else .inr none
  | "drawBehind", _ :: .ext (.modifier ops) :: rest
  | "drawWithContent", _ :: .ext (.modifier ops) :: rest
  | "drawWithCache", _ :: .ext (.modifier ops) :: rest =>
    if cls == "androidx/compose/ui/draw/DrawModifierKt" &&
       desc == "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;" then
      umTcrNextState st (.ext (.modifier (ops ++ [.drawTaint method])) :: rest)
    else .inr none
  | "alpha", .f32 a :: .ext (.modifier ops) :: rest =>
    if cls == "androidx/compose/ui/draw/AlphaKt" &&
       desc == "(Landroidx/compose/ui/Modifier;F)Landroidx/compose/ui/Modifier;" then
      umTcrNextState st (.ext (.modifier (ops ++ [.alpha (a == Float32.ofBits 1065353216)])) :: rest)
    else .inr none
  -- Layout measure policies, Spacer, Switch, Canvas
  | "rowMeasurePolicy", _ :: .ext .composer :: _ :: _ :: rest =>
    if cls == "androidx/compose/foundation/layout/RowKt" &&
       desc == "(Landroidx/compose/foundation/layout/Arrangement$Horizontal;Landroidx/compose/ui/Alignment$Vertical;Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/layout/MeasurePolicy;" then
      umTcrNextState st (.ext (.measurePolicy "Row") :: rest)
    else .inr none
  | "columnMeasurePolicy", _ :: .ext .composer :: _ :: _ :: rest =>
    if cls == "androidx/compose/foundation/layout/ColumnKt" &&
       desc == "(Landroidx/compose/foundation/layout/Arrangement$Vertical;Landroidx/compose/ui/Alignment$Horizontal;Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/layout/MeasurePolicy;" then
      umTcrNextState st (.ext (.measurePolicy "Column") :: rest)
    else .inr none
  | "maybeCachedBoxMeasurePolicy", _ :: _ :: rest =>
    if cls == "androidx/compose/foundation/layout/BoxKt" &&
       desc == "(Landroidx/compose/ui/Alignment;Z)Landroidx/compose/ui/layout/MeasurePolicy;" then
      umTcrNextState st (.ext (.measurePolicy "Box") :: rest)
    else .inr none
  | "Spacer", _ :: .ext .composer :: _ :: rest =>
    if cls == "androidx/compose/foundation/layout/SpacerKt" &&
       desc == "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" then
      umTcrNextState st rest
    else .inr none
  | "Switch", stk =>
    if cls == "androidx/compose/material3/SwitchKt" &&
       desc == "(ZLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function2;ZLandroidx/compose/material3/SwitchColors;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/runtime/Composer;II)V" then
      match umTcrPopN 10 [] stk with | some (_, rest) => umTcrNextState st rest | none => .inr none
    else .inr none
  | "Canvas", _ :: .ext .composer :: _ :: _ :: rest =>
    if cls == "androidx/compose/foundation/CanvasKt" &&
       desc == "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)V" then
      umTcrNextState st rest { st.heap with theme := st.heap.theme.recordBoxDrawnSibling }
    else .inr none
  -- Verified Material 3 ColorSchemes & Theme_nonAndroidKt
  | "lightColorScheme-_VG5OTI$default", stk =>
    if cls == "androidx/compose/material3/ColorSchemeKt" &&
       desc == "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;" then
      match umTcrPopN 51 [] stk with
      | some (args, rest) =>
        if umTcrCheckDefaultColorSchemeArgs 48 args then
          umTcrNextState st (.ext (.colorScheme m3DefaultLightColorScheme) :: rest)
        else .inr none
      | none => .inr none
    else .inr none
  | "darkColorScheme-_VG5OTI$default", stk =>
    if cls == "androidx/compose/material3/ColorSchemeKt" &&
       desc == "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;" then
      match umTcrPopN 51 [] stk with
      | some (args, rest) =>
        if umTcrCheckDefaultColorSchemeArgs 48 args then
          umTcrNextState st (.ext (.colorScheme m3DefaultDarkColorScheme) :: rest)
        else .inr none
      | none => .inr none
    else .inr none
  | "getLightColorScheme", chV :: compV :: recvV :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/Theme_nonAndroidKt" &&
       desc == "(Lcom/alexvanyo/composelife/ui/mobile/ComposeLifeTheme;Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" then
      match disp.runGetLightColorScheme [recvV, compV, chV] st.jvmHeap st.heap with
      | some (some retV, jh', hp') => umTcrNextState st (retV :: rest) hp' jh'
      | _ => .inr none
    else .inr none
  | "getDarkColorScheme", chV :: compV :: recvV :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/Theme_nonAndroidKt" &&
       desc == "(Lcom/alexvanyo/composelife/ui/mobile/ComposeLifeTheme;Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" then
      match disp.runGetDarkColorScheme [recvV, compV, chV] st.jvmHeap st.heap with
      | some (some retV, jh', hp') => umTcrNextState st (retV :: rest) hp' jh'
      | _ => .inr none
    else .inr none
  | "MaterialTheme", .i32 defMask :: .i32 _ :: .ext .composer :: .ext contentFn :: _typo :: _shapes :: .ext (.colorScheme s) :: rest =>
    if cls == "androidx/compose/material3/MaterialThemeKt" &&
       desc == umTcrMaterialThemeDesc &&
       (defMask &&& 13) == 0 then
      -- MaterialTheme ONLY provides CompositionLocals (`scheme := s`); it paints ZERO Surface!
      -- Preserve `st.heap.theme.frames` unchanged so missing a real `Surface` fails closed!
      let hpInit := { st.heap with
        theme := { st.heap.theme with scheme := s }
        installedScheme := some s }
      match disp.runComposableFn contentFn [.ext .composer, .i32 0] st.jvmHeap hpInit with
      | some (jh', hp') => umTcrNextState st rest hp' jh'
      | none => .inr none
    else .inr none
  | "CompositionLocalProvider", .i32 _ :: .ext .composer :: .ext contentFn :: .ext prov :: rest =>
    if cls == "androidx/compose/runtime/CompositionLocalKt" &&
       desc == "(Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" then
      match prov with
      | .providedApplied b =>
        let hp0 := { st.heap with localThemeApplied := b }
        match disp.runComposableFn contentFn [.ext .composer, .i32 0] st.jvmHeap hp0 with
        | some (jh', hp') => umTcrNextState st rest hp' jh'
        | none => .inr none
      | .providedLocalBg c =>
        let r? := umTcrLookupColorRole st.heap.fetchedColorRoles c
        let hp0 :=
          { st.heap with
            theme := umTcrSetLocalBg st.heap.theme r? c
            lastProvidedLocalBg := some (r?, c) }
        match disp.runComposableFn contentFn [.ext .composer, .i32 0] st.jvmHeap hp0 with
        | some (jh', hp') => umTcrNextState st rest hp' jh'
        | none => .inr none
      | _ => .inr none
    else .inr none
  | "Surface-T9BRK9s", .i32 defMask :: .i32 _ :: .ext .composer :: .ext contentFn :: _border :: _shElev ::
      .f32 tonalElev :: .i64 contentCol :: .i64 colorBits :: _shape :: modVal :: rest =>
    if cls == "androidx/compose/material3/SurfaceKt" &&
       desc == umTcrSurfaceDesc then
      match umTcrModOpsOf modVal with
      | some modOps =>
        let trWithMod := umTcrApplyModOps st.heap.theme modOps
        let contentRoleSpec : Option (Option M3ColorRole) :=
          if (defMask &&& 8) != 0 then
            some none
          else
            match umTcrLookupColorRole st.heap.fetchedColorRoles contentCol with
            | some cRole => some (some cRole)
            | none => none
        let tonalAlpha? : Option Nat :=
          if (defMask &&& 16) != 0 then
            some 0
          else
            umTcrTonalElevAlpha? tonalElev
        let trSurf :=
          match contentRoleSpec, tonalAlpha? with
          | some cOverride?, some 0 =>
            if (defMask &&& 4) != 0 then
              trWithMod.enterOpaqueSurface .surface cOverride?
            else
              match umTcrLookupColorRole st.heap.fetchedColorRoles colorBits with
              | some r => trWithMod.enterOpaqueSurface r cOverride?
              | none => trWithMod.enterDrawModifier "non-M3 Surface color"
          | some cOverride?, some a =>
            let bgRole? : Option M3ColorRole :=
              if (defMask &&& 4) != 0 then some M3ColorRole.surface
              else umTcrLookupColorRole st.heap.fetchedColorRoles colorBits
            match bgRole? with
            | some M3ColorRole.surface =>
              let trTonal := trWithMod.enterTonalSurface a
              match cOverride? with
              | none => trTonal
              | some cRole =>
                match trTonal.frames with
                | f :: fRest =>
                  { trTonal with frames :=
                      { f with contentRole := cRole, contentColor := trTonal.scheme.colorOfRole cRole } :: fRest }
                | [] => trTonal
            | some _ => trWithMod.enterDrawModifier "non-surface Surface with tonalElevation"
            | none => trWithMod.enterDrawModifier "non-M3 Surface color"
          | none, _ => trWithMod.enterDrawModifier "non-M3 explicit Surface contentColor"
          | _, none => trWithMod.enterDrawModifier "excessive/unverified Surface tonalElevation"
        let hp0 := { st.heap with theme := { trSurf with scheme := st.heap.theme.scheme } }
        match disp.runComposableFn contentFn [.ext .composer, .i32 0] st.jvmHeap hp0 with
        | some (jh', hp') =>
          let trExit := { umTcrExitModOps hp'.theme.exitFrame modOps.length with scheme := st.heap.theme.scheme }
          umTcrNextState st rest { hp' with theme := trExit } jh'
        | none => .inr none
      | none => .inr none
    else .inr none
  | "Text-Nvy7gAk", stk =>
    if cls == "androidx/compose/material3/TextKt" &&
       desc == umTcrTextDesc then
      match umTcrPopN 22 [] stk with
      | some ([.str txt, modVal, .i64 colorBits, _, _, _, _, _, _, _, _, _, _, _, _, _, _, styleVal, .ext .composer, _, _, .i32 defMask], rest) =>
        match umTcrModOpsOf modVal with
        | some modOps =>
          let tr0 := umTcrApplyModOps st.heap.theme modOps
          let colorDefaulted := (defMask &&& 4) != 0 || colorBits == 16
          let styleDefaulted := (defMask &&& 131072) != 0 || styleVal.isNull
          let (expRole, expCol) :=
            if !colorDefaulted then
              (umTcrLookupColorRole st.heap.fetchedColorRoles colorBits, some colorBits)
            else if styleDefaulted then
              (none, none)
            else
              -- Explicit TextStyle with unspecified Text color: fail closed (style.color may override)
              (none, some 0)
          let tr1 := tr0.recordText txt expRole expCol st.heap.currentEnabled 14 false
          let tr2 := umTcrExitModOps tr1 modOps.length
          umTcrNextState st rest { st.heap with theme := tr2 }
        | none => .inr none
      | _ => .inr none
    else .inr none
  | "TextField", stk =>
    if cls == "androidx/compose/material3/TextFieldKt" &&
       desc == umTcrTextFieldDesc then
      match umTcrPopN 30 [] stk with
      | some ([_, modVal, .i32 enabledI, _, _, _, .ext lblLam, .ext phLam, _, _, _, _, _, .i32 isErrI, _, _, _, _, _, _, _, _, _, _, _, .ext .composer, _, _, _, .i32 defMask], rest) =>
        match umTcrModOpsOf modVal with
        | some modOps =>
          let trMod := umTcrApplyModOps st.heap.theme modOps
          let prevEnabled := st.heap.currentEnabled
          let effEnabled := prevEnabled && (if (defMask &&& 4) != 0 then true else (enabledI != 0))
          let effIsErr := if (defMask &&& 8192) != 0 then false else (isErrI != 0)
          let defaultsOk := (defMask &&& 4194304) != 0 && (defMask &&& 16) != 0
          let lblRole : M3ColorRole := if effIsErr then .error else .onSurfaceVariant
          let trLbl :=
            if defaultsOk then trMod.enterOpaqueSurface .surfaceContainerHighest (some lblRole)
            else trMod.enterDrawModifier "custom TextField colors/textStyle"
          let hpLbl := { st.heap with theme := trLbl, currentEnabled := effEnabled }
          match disp.runComposableFn lblLam [.ext .composer, .i32 0] st.jvmHeap hpLbl with
          | some (jh1, hp1) =>
            let trPh :=
              if defaultsOk then hp1.theme.exitFrame.enterOpaqueSurface .surfaceContainerHighest (some .onSurfaceVariant)
              else hp1.theme.exitFrame.enterDrawModifier "custom TextField colors/textStyle"
            let hpPh := { hp1 with theme := trPh, currentEnabled := effEnabled }
            match disp.runComposableFn phLam [.ext .composer, .i32 0] jh1 hpPh with
            | some (jh2, hp2) =>
              let trEnd := umTcrExitModOps hp2.theme.exitFrame modOps.length
              umTcrNextState st rest { hp2 with theme := trEnd, currentEnabled := prevEnabled } jh2
            | none => .inr none
          | none => .inr none
        | none => .inr none
      | _ => .inr none
    else .inr none
  | "DropdownMenu-IlH_yew", stk =>
    if cls == "androidx/compose/material3/SkikoMenu_skikoKt" &&
       desc == umTcrDropdownMenuDesc then
      match umTcrPopN 16 [] stk with
      | some ([.i32 expI, _, modVal, _, _, _, _, .i64 containerColBits, .f32 tonalElev, _, _, .ext contentLam, .ext .composer, _, _, .i32 defMask], rest) =>
        match umTcrModOpsOf modVal with
        | some modOps =>
          if expI != 0 then
            let trMod := umTcrApplyModOps st.heap.theme modOps
            let trMenu :=
              if (defMask &&& 128) != 0 && (defMask &&& 256) != 0 then
                trMod.enterOpaqueSurface .surfaceContainer
              else if (defMask &&& 256) != 0 || tonalElev.toBits == 0 then
                if (defMask &&& 128) != 0 then
                  trMod.enterOpaqueSurface .surfaceContainer
                else
                  match umTcrLookupColorRole st.heap.fetchedColorRoles containerColBits with
                  | some r => trMod.enterOpaqueSurface r
                  | none => trMod.enterDrawModifier "non-M3 DropdownMenu containerColor"
              else
                trMod.enterDrawModifier "non-default DropdownMenu tonalElevation"
            let hpMenu := { st.heap with theme := trMenu }
            match disp.runComposableFn contentLam [.ext .columnScope, .ext .composer, .i32 0] st.jvmHeap hpMenu with
            | some (jh', hp') =>
              let trEnd := umTcrExitModOps hp'.theme.exitFrame modOps.length
              umTcrNextState st rest { hp' with theme := trEnd } jh'
            | none => .inr none
          else umTcrNextState st rest
        | none => .inr none
      | _ => .inr none
    else .inr none
  | "DropdownMenuItem", stk =>
    if cls == "androidx/compose/material3/SkikoMenu_skikoKt" &&
       desc == umTcrDropdownMenuItemDesc then
      match umTcrPopN 12 [] stk with
      | some ([.ext textLam, _, modVal, _, _, .i32 enabledI, _, _, _, .ext .composer, _, .i32 defMask], rest) =>
        match umTcrModOpsOf modVal with
        | some modOps =>
          let prevEnabled := st.heap.currentEnabled
          let effEnabled := prevEnabled && (if (defMask &&& 32) != 0 then true else (enabledI != 0))
          let trMod := umTcrApplyModOps st.heap.theme modOps
          let colorsDef := (defMask &&& 64) != 0
          let trItem := if colorsDef then trMod else trMod.enterDrawModifier "custom DropdownMenuItem colors"
          let extraPop := if colorsDef then 0 else 1
          let hp0 := { st.heap with theme := trItem, currentEnabled := effEnabled }
          match disp.runComposableFn textLam [.ext .composer, .i32 0] st.jvmHeap hp0 with
          | some (jh', hp') =>
            let trEnd := umTcrExitModOps hp'.theme (modOps.length + extraPop)
            umTcrNextState st rest { hp' with theme := trEnd, currentEnabled := prevEnabled } jh'
          | none => .inr none
        | none => .inr none
      | _ => .inr none
    else .inr none
  | "stepsToTickFractions", stepsV :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt" && desc == "(I)Ljava/util/List;" then
      match disp.runStepsToTickFractions [stepsV] st.jvmHeap st.heap with
      | some (some retV, jh', hp') => umTcrNextState st (retV :: rest) hp' jh'
      | _ => .inr none
    else .inr none
  | "toSlider", argV :: bij :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt" then
      if desc == "(Lcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;Ljava/lang/Comparable;)F" then
        match disp.runToSliderVal [bij, argV] st.jvmHeap st.heap with
        | some (some retV, jh', hp') => umTcrNextState st (retV :: rest) hp' jh'
        | _ => .inr none
      else if desc == "(Lcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;Lkotlin/ranges/ClosedRange;)Lkotlin/ranges/ClosedFloatingPointRange;" then
        match disp.runToSliderRange [bij, argV] st.jvmHeap st.heap with
        | some (some retV, jh', hp') => umTcrNextState st (retV :: rest) hp' jh'
        | _ => .inr none
      else .inr none
    else .inr none
  | "rangeTo", .f32 hi :: .f32 lo :: rest =>
    if cls == "kotlin/ranges/RangesKt" then
      umTcrNextState st (.ext (.closedFloatRange lo hi) :: rest)
    else .inr none
  | "emptyList", rest =>
    if cls == "kotlin/collections/CollectionsKt" then
      umTcrNextState st (.ext (.optionList []) :: rest)
    else .inr none
  | "PlatformSlider", stk =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/PlatformSlider_nonAndroidKt" &&
       desc == umTcrPlatformSliderDesc then
      match umTcrPopN 12 [] stk with | some (_, rest) => umTcrNextState st rest | none => .inr none
    else .inr none
  | "TextFieldDropdown$lambda$1", .ext .mutableExpanded :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt" &&
       desc == "(Landroidx/compose/runtime/MutableState;)Z" then
      umTcrNextState st (.i32 (if st.heap.dropdownExpanded then 1 else 0) :: rest)
    else .inr none
  | "getLocalBackgroundColor", rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/LocalBackgroundColorKt" &&
       desc == "()Landroidx/compose/runtime/ProvidableCompositionLocal;" then
      umTcrNextState st (.ext (.providableLocal "LocalBackgroundColor") :: rest)
    else .inr none
  | "get_sealedEnum", .ext .layoutTypesCompanion :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffold_desktopKt" &&
       desc == "(Lcom/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$Companion;)Lcom/livefront/sealedenum/SealedEnum;" then
      umTcrNextState st (.ext .sealedEnumObj :: rest)
    else .inr none
  | "ListDetailPaneScaffold$lambda$0", .ext (.stateNavHistory b) :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt" &&
       desc == "(Landroidx/compose/runtime/State;)Landroidx/navigationevent/NavigationEventHistory;" then
      umTcrNextState st (.ext (.navHistory b) :: rest)
    else .inr none
  | "ListDetailPaneScaffold$lambda$1", .ext (.stateFn fn) :: rest
  | "ListDetailPaneScaffold$lambda$2", .ext (.stateFn fn) :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt" &&
       desc == "(Landroidx/compose/runtime/State;)Lkotlin/jvm/functions/Function2;" then
      umTcrNextState st (.ext fn :: rest)
    else .inr none
  | "ListDetailPaneScaffold$lambda$6$0$2$1$0", .ext (.stateBool b) :: rest
  | "ListDetailPaneScaffold$lambda$6$0$2$1$1", .ext (.stateBool b) :: rest
  | "ListDetailPaneScaffold$lambda$6$0$2$1$2", .ext (.stateBool b) :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt" &&
       desc == "(Landroidx/compose/runtime/State;)Z" then
      umTcrNextState st (.i32 (if b then 1 else 0) :: rest)
    else .inr none
  | "_get_lambda__1041211975_$lambda$0$2", .ext (.stateF32 f) :: rest
  | "_get_lambda__1041211975_$lambda$0$7", .ext (.stateF32 f) :: rest
  | "_get_lambda__1041211975_$lambda$0$13", .ext (.stateF32 f) :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$ListDetailPaneScaffoldKt" &&
       desc == "(Landroidx/compose/runtime/State;)F" then
      umTcrNextState st (.f32 f :: rest)
    else .inr none
  | "_get_lambda__1041211975_$lambda$0$9", .ext (.stateDp d) :: rest
  | "_get_lambda__1041211975_$lambda$0$11", .ext (.stateDp d) :: rest =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$ListDetailPaneScaffoldKt" &&
       desc == "(Landroidx/compose/runtime/State;)F" then
      umTcrNextState st (.f32 d :: rest)
    else .inr none
  | "AnimatedContent", stk =>
    if cls == "com/alexvanyo/composelife/ui/util/AnimatedContentKt" &&
       desc == umTcrAnimatedContentDesc then
      match umTcrPopN 13 [] stk with
      | some ([.heapRef tsAddr, modVal, _, _, _, _, _, _, _, .ext contentLam, .ext .composer, _, _], rest) =>
        match umTcrModOpsOf modVal, st.jvmHeap.readField? (.heapRef tsAddr) "current" with
        | some modOps, some (.boxedBool showList)
        | some modOps, some (.ext (.boxedBool showList)) =>
          let hp0 := { st.heap with theme := umTcrApplyModOps st.heap.theme modOps }
          match disp.runComposableFn contentLam [.i32 (if showList then 1 else 0), .ext .composer, .i32 0] st.jvmHeap hp0 with
          | some (jh', hp') =>
            let trEnd := umTcrExitModOps hp'.theme modOps.length
            umTcrNextState st rest { hp' with theme := trEnd } jh'
          | none => .inr none
        | _, _ => .inr none
      | _ => .inr none
    else .inr none
  | _, _ => .inr none

private def umTcrMkHooks (disp : UmTcrDispatcher) : Jvm.JvmHooks UmTcrExt UmTcrHeap :=
  { isZero? := fun v =>
      match v with
      | .i32 x => some (x == 0)
      | _ => none
    beqRefExt := umTcrBeqRefExt
    resolveStatic := umTcrResolveStatic
    stepNewClass := fun st cls =>
      let (addr, h') := st.jvmHeap.alloc (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    checkInstanceOf := umTcrCheckInstanceOf
    checkCast := umTcrCheckCast
    isSubtypeOf := umTcrIsSubtypeOf
    stepInvokeDynamic := fun st _bsm target desc =>
      match umTcrLambdaCapCount? desc with
      | some nCap =>
        match umTcrPopN nCap [] st.stack with
        | some (caps, rest) => umTcrNextState st (.ext (.lambdaVal target caps) :: rest)
        | none => .inr none
      | none => .inr none
    stepInvokeSpecial := umTcrStepInvokeSpecial
    stepInvokeInterface := umTcrStepInvokeInterface disp
    stepInvokeVirtual := umTcrStepInvokeVirtual disp
    stepInvokeStatic := umTcrStepInvokeStatic disp }

private def umTcrEvalVal (hooks : Jvm.JvmHooks UmTcrExt UmTcrHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (args : List UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    Option (Option UmTcrVal × Jvm.JvmHeap UmTcrExt × UmTcrHeap) :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (umTcrInitState (umTcrArgsToSlots 0 args) hp jh) with
  | some (ret, endSt) => some (some ret, endSt.jvmHeap, endSt.heap)
  | none => none

private def umTcrEvalVoid (hooks : Jvm.JvmHooks UmTcrExt UmTcrHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (args : List UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    Option (Jvm.JvmHeap UmTcrExt × UmTcrHeap) :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (umTcrInitState (umTcrArgsToSlots 0 args) hp jh) with
  | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
  | none => none

private def umTcrOverrideLocals : List (Nat × UmTcrVal) → (Nat → UmTcrVal) → Nat → UmTcrVal
  | [], base, k => base k
  | (i, v) :: rest, base, k => if k == i then v else umTcrOverrideLocals rest base k

private theorem umTcr_eq_overrideLocals (ks : List (Nat × UmTcrVal)) (locs : Nat → UmTcrVal)
    (h : ks.map (fun p => locs p.1) = ks.map Prod.snd) :
    locs = umTcrOverrideLocals ks locs := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    funext k
    unfold umTcrOverrideLocals
    split
    · rename_i hk
      have : k = p.1 := beq_iff_eq.mp hk
      subst this; exact h.1
    · exact congrFun (ih h.2) k

private theorem umTcr_stepInvokeStatic_text
    (disp : UmTcrDispatcher) (pc : Nat) (txt : String) (modVal : UmTcrVal) (modOps : List UmTcrModOp)
    (colorBits : UInt64)
    (a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 styleVal a19 a20 : UmTcrVal)
    (defMask : UInt32) (rest : List UmTcrVal) (locs : Nat → UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap)
    {desc : String} (hDesc : desc = umTcrTextDesc)
    (hMod : umTcrModOpsOf modVal = some modOps)
    (hColorDef : ((defMask &&& 4) != 0 || colorBits == 16) = true)
    (hStyleDef : ((defMask &&& 131072) != 0 || styleVal.isNull) = true) :
    let tr0 := umTcrApplyModOps hp.theme modOps
    let tr2 := umTcrExitModOps (tr0.recordText txt none none hp.currentEnabled 14 false) modOps.length
    Jvm.stepInvokeStaticGeneric (umTcrMkHooks disp)
      ⟨pc, .i32 defMask :: a20 :: a19 :: .ext .composer :: styleVal :: a16 :: a15 :: a14 ::
           a13 :: a12 :: a11 :: a10 :: a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 ::
           .i64 colorBits :: modVal :: .str txt :: rest,
        locs, jh, hp⟩
      "androidx/compose/material3/TextKt" "Text-Nvy7gAk" desc =
      .inl (some ⟨pc + 1, rest, locs, jh, { hp with theme := tr2 }⟩) := by
  dsimp only
  change (if (desc == umTcrTextDesc) = true then
      match umTcrModOpsOf modVal with
      | some ops =>
        let tr0 := umTcrApplyModOps hp.theme ops
        let colorDefaulted := (defMask &&& 4) != 0 || colorBits == 16
        let styleDefaulted := (defMask &&& 131072) != 0 || styleVal.isNull
        let (expRole, expCol) :=
          if !colorDefaulted then
            (umTcrLookupColorRole hp.fetchedColorRoles colorBits, some colorBits)
          else if styleDefaulted then
            (none, none)
          else
            (none, some 0)
        let tr2 := umTcrExitModOps (tr0.recordText txt expRole expCol hp.currentEnabled 14 false) ops.length
        Sum.inl (some (⟨pc + 1, rest, locs, jh, { hp with theme := tr2 }⟩ : UmTcrState))
      | none => Sum.inr none
    else Sum.inr none) = _
  rw [hDesc, beq_self_eq_true, hMod]
  simp only [hColorDef, hStyleDef, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem umTcr_stepInvokeSpecial_typography
    (disp : UmTcrDispatcher) (pc : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UmTcrVal)
    (addr : Nat) (rest : List UmTcrVal) (locs : Nat → UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap)
    {desc : String} (hDesc : desc = umTcrTypographyInitDesc) :
    Jvm.stepInvokeSpecialGeneric (umTcrMkHooks disp)
      ⟨pc, a16 :: a15 :: a14 :: a13 :: a12 :: a11 :: a10 :: a9 :: a8 :: a7 ::
           a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: .heapRef addr :: rest, locs, jh, hp⟩
      "androidx/compose/material3/Typography" "<init>" desc =
      .inl (some ⟨pc + 1, rest, locs, jh, hp⟩) := by
  change (if (desc == umTcrTypographyInitDesc) = true then
      Sum.inl (some (⟨pc + 1, rest, locs, jh, hp⟩ : UmTcrState))
    else Sum.inr none) = _
  rw [hDesc, beq_self_eq_true]
  rfl

private theorem umTcr_stepInvokeVirtual_decorator
    (disp : UmTcrDispatcher) (pc : Nat)
    (a0 a2 a3 a4 a5 a7 a8 a9 a10 a11 a12 a14 a15 a18 a19 : UmTcrVal)
    (enabledI isErrI defMask : UInt32) (lblLam contLam : UmTcrExt)
    (rest : List UmTcrVal) (locs : Nat → UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap)
    {desc : String} (hDesc : desc = umTcrDecoratorDesc) :
    Jvm.stepInvokeVirtualGeneric (umTcrMkHooks disp)
      ⟨pc, .i32 defMask :: a19 :: a18 :: .ext .composer :: .ext contLam :: a15 :: a14 ::
           .i32 isErrI :: a12 :: a11 :: a10 :: a9 :: a8 :: a7 :: .ext lblLam ::
           a5 :: a4 :: a3 :: a2 :: .i32 enabledI :: a0 :: .ext .outlinedTextFieldDefaults :: rest,
        locs, jh, hp⟩
      "androidx/compose/material3/OutlinedTextFieldDefaults" "decorator" desc =
      .inl (some ⟨pc + 1,
        .ext (.textFieldDecorator lblLam contLam (enabledI != 0)
          (if (defMask &&& 8192) != 0 then false else (isErrI != 0))
          ((defMask &&& 16384) != 0)) :: rest,
        locs, jh, hp⟩) := by
  change (if (desc == umTcrDecoratorDesc) = true then
      Sum.inl (some (⟨pc + 1,
        .ext (.textFieldDecorator lblLam contLam (enabledI != 0)
          (if (defMask &&& 8192) != 0 then false else (isErrI != 0))
          ((defMask &&& 16384) != 0)) :: rest,
        locs, jh, hp⟩ : UmTcrState))
    else Sum.inr none) = _
  rw [hDesc, beq_self_eq_true]
  rfl

private theorem umTcr_stepInvokeStatic_textField
    (disp : UmTcrDispatcher) (pc : Nat)
    (a0 a3 a4 a5 a8 a9 a10 a11 a12 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a26 a27 a28 : UmTcrVal)
    (modOps : List UmTcrModOp) (enabledI isErrI defMask : UInt32) (lblLam phLam : UmTcrExt)
    (rest : List UmTcrVal) (locs : Nat → UmTcrVal)
    (jh jh1 jh2 : Jvm.JvmHeap UmTcrExt) (hp hp1 hp2 : UmTcrHeap)
    {desc : String} (hDesc : desc = umTcrTextFieldDesc)
    (hLbl :
      let trMod := umTcrApplyModOps hp.theme modOps
      let effEnabled := hp.currentEnabled && (if (defMask &&& 4) != 0 then true else (enabledI != 0))
      let effIsErr := if (defMask &&& 8192) != 0 then false else (isErrI != 0)
      let defaultsOk := (defMask &&& 4194304) != 0 && (defMask &&& 16) != 0
      let lblRole : M3ColorRole := if effIsErr then .error else .onSurfaceVariant
      let trLbl :=
        if defaultsOk then trMod.enterOpaqueSurface .surfaceContainerHighest (some lblRole)
        else trMod.enterDrawModifier "custom TextField colors/textStyle"
      disp.runComposableFn lblLam [.ext .composer, .i32 0] jh
        { hp with theme := trLbl, currentEnabled := effEnabled } = some (jh1, hp1))
    (hPh :
      let effEnabled := hp.currentEnabled && (if (defMask &&& 4) != 0 then true else (enabledI != 0))
      let defaultsOk := (defMask &&& 4194304) != 0 && (defMask &&& 16) != 0
      let trPh :=
        if defaultsOk then hp1.theme.exitFrame.enterOpaqueSurface .surfaceContainerHighest (some .onSurfaceVariant)
        else hp1.theme.exitFrame.enterDrawModifier "custom TextField colors/textStyle"
      disp.runComposableFn phLam [.ext .composer, .i32 0] jh1
        { hp1 with theme := trPh, currentEnabled := effEnabled } = some (jh2, hp2)) :
    Jvm.stepInvokeStaticGeneric (umTcrMkHooks disp)
      ⟨pc, .i32 defMask :: a28 :: a27 :: a26 :: .ext .composer :: a24 :: a23 :: a22 :: a21 ::
           a20 :: a19 :: a18 :: a17 :: a16 :: a15 :: a14 :: .i32 isErrI :: a12 :: a11 ::
           a10 :: a9 :: a8 :: .ext phLam :: .ext lblLam :: a5 :: a4 :: a3 :: .i32 enabledI ::
           .ext (.modifier modOps) :: a0 :: rest,
        locs, jh, hp⟩
      "androidx/compose/material3/TextFieldKt" "TextField" desc =
      .inl (some ⟨pc + 1, rest, locs, jh2,
        { hp2 with theme := umTcrExitModOps hp2.theme.exitFrame modOps.length,
                   currentEnabled := hp.currentEnabled }⟩) := by
  change (if (desc == umTcrTextFieldDesc) = true then
      let trMod := umTcrApplyModOps hp.theme modOps
      let prevEnabled := hp.currentEnabled
      let effEnabled := prevEnabled && (if (defMask &&& 4) != 0 then true else (enabledI != 0))
      let effIsErr := if (defMask &&& 8192) != 0 then false else (isErrI != 0)
      let defaultsOk := (defMask &&& 4194304) != 0 && (defMask &&& 16) != 0
      let lblRole : M3ColorRole := if effIsErr then .error else .onSurfaceVariant
      let trLbl :=
        if defaultsOk then trMod.enterOpaqueSurface .surfaceContainerHighest (some lblRole)
        else trMod.enterDrawModifier "custom TextField colors/textStyle"
      match disp.runComposableFn lblLam [.ext .composer, .i32 0] jh
        { hp with theme := trLbl, currentEnabled := effEnabled } with
      | some (jh1', hp1') =>
        let trPh :=
          if defaultsOk then hp1'.theme.exitFrame.enterOpaqueSurface .surfaceContainerHighest (some .onSurfaceVariant)
          else hp1'.theme.exitFrame.enterDrawModifier "custom TextField colors/textStyle"
        match disp.runComposableFn phLam [.ext .composer, .i32 0] jh1'
          { hp1' with theme := trPh, currentEnabled := effEnabled } with
        | some (jh2', hp2') =>
          Sum.inl (some (⟨pc + 1, rest, locs, jh2',
            { hp2' with theme := umTcrExitModOps hp2'.theme.exitFrame modOps.length,
                        currentEnabled := prevEnabled }⟩ : UmTcrState))
        | none => Sum.inr none
      | none => Sum.inr none
    else Sum.inr none) = _
  rw [hDesc, beq_self_eq_true]
  dsimp only at hLbl hPh ⊢
  rw [hLbl]
  dsimp only
  rw [hPh]
  rfl

private theorem umTcr_stepInvokeStatic_materialTheme
    (disp : UmTcrDispatcher) (pc : Nat) (defMask ch : UInt32) (contentFn : UmTcrExt)
    (typo shapes : UmTcrVal) (s : M3ColorSchemeModel) (rest : List UmTcrVal)
    (locs : Nat → UmTcrVal) (jh jh' : Jvm.JvmHeap UmTcrExt) (hp hp' : UmTcrHeap)
    {desc : String} (hDesc : desc = umTcrMaterialThemeDesc)
    (hMask : ((defMask &&& 13) == 0) = true)
    (hContent : disp.runComposableFn contentFn [.ext .composer, .i32 0] jh
      { hp with theme := { hp.theme with scheme := s }, installedScheme := some s } = some (jh', hp')) :
    Jvm.stepInvokeStaticGeneric (umTcrMkHooks disp)
      ⟨pc, .i32 defMask :: .i32 ch :: .ext .composer :: .ext contentFn :: typo :: shapes ::
           .ext (.colorScheme s) :: rest, locs, jh, hp⟩
      "androidx/compose/material3/MaterialThemeKt" "MaterialTheme" desc =
      .inl (some ⟨pc + 1, rest, locs, jh', hp'⟩) := by
  change (if ((desc == umTcrMaterialThemeDesc) && ((defMask &&& 13) == 0)) = true then
      match disp.runComposableFn contentFn [.ext .composer, .i32 0] jh
        { hp with theme := { hp.theme with scheme := s }, installedScheme := some s } with
      | some (jh1, hp1) => Sum.inl (some (⟨pc + 1, rest, locs, jh1, hp1⟩ : UmTcrState))
      | none => Sum.inr none
    else Sum.inr none) = _
  rw [hDesc, beq_self_eq_true, hMask]
  dsimp only
  rw [hContent]
  rfl

private theorem umTcr_stepInvokeStatic_platformSlider
    (disp : UmTcrDispatcher) (pc : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : UmTcrVal)
    (rest : List UmTcrVal) (locs : Nat → UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap)
    {desc : String} (hDesc : desc = umTcrPlatformSliderDesc) :
    Jvm.stepInvokeStaticGeneric (umTcrMkHooks disp)
      ⟨pc, a11 :: a10 :: a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest,
       locs, jh, hp⟩
      "com/alexvanyo/composelife/ui/mobile/component/PlatformSlider_nonAndroidKt" "PlatformSlider" desc =
      .inl (some ⟨pc + 1, rest, locs, jh, hp⟩) := by
  change (if (desc == umTcrPlatformSliderDesc) = true then
      Sum.inl (some (⟨pc + 1, rest, locs, jh, hp⟩ : UmTcrState))
    else Sum.inr none) = _
  rw [hDesc, beq_self_eq_true]
  rfl

private theorem umTcr_stepInvokeInterface_fn2
    (disp : UmTcrDispatcher) (pc : Nat) (ch : UInt32) (fn : UmTcrExt)
    (rest : List UmTcrVal) (locs : Nat → UmTcrVal)
    (jh jh' : Jvm.JvmHeap UmTcrExt) (hp hp' : UmTcrHeap)
    (hFn : disp.runComposableFn fn [.ext .composer, .i32 ch] jh hp = some (jh', hp')) :
    Jvm.stepInvokeInterfaceGeneric (umTcrMkHooks disp)
      ⟨pc, .boxedInt ch :: .ext .composer :: .ext fn :: rest, locs, jh, hp⟩
      "kotlin/jvm/functions/Function2" "invoke" "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, .ext .unitObj :: rest, locs, jh', hp'⟩) := by
  change (match disp.runComposableFn fn [.ext .composer, .i32 ch] jh hp with
    | some (jh1, hp1) => Sum.inl (some (⟨pc + 1, .ext .unitObj :: rest, locs, jh1, hp1⟩ : UmTcrState))
    | none => Sum.inr none) = _
  rw [hFn]

private theorem umTcr_stepInvokeStatic_surface_default127
    (disp : UmTcrDispatcher) (pc : Nat) (ch : UInt32) (contentFn : UmTcrExt)
    (border shElev shape : UmTcrVal) (tonalElev : Float32) (contentCol colorBits : UInt64)
    (rest : List UmTcrVal) (locs : Nat → UmTcrVal)
    (jh jh' : Jvm.JvmHeap UmTcrExt) (hp hp' : UmTcrHeap)
    {desc : String} (hDesc : desc = umTcrSurfaceDesc)
    (hContent : disp.runComposableFn contentFn [.ext .composer, .i32 0] jh
      { hp with theme := { hp.theme.enterOpaqueSurface .surface none with scheme := hp.theme.scheme } } =
      some (jh', hp')) :
    Jvm.stepInvokeStaticGeneric (umTcrMkHooks disp)
      ⟨pc, .i32 127 :: .i32 ch :: .ext .composer :: .ext contentFn :: border :: shElev ::
           .f32 tonalElev :: .i64 contentCol :: .i64 colorBits :: shape :: .null :: rest,
        locs, jh, hp⟩
      "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" desc =
      .inl (some ⟨pc + 1, rest, locs, jh', { hp' with theme := { hp'.theme.exitFrame with scheme := hp.theme.scheme } }⟩) := by
  change (if (desc == umTcrSurfaceDesc) = true then
      match disp.runComposableFn contentFn [.ext .composer, .i32 0] jh
        { hp with theme := { hp.theme.enterOpaqueSurface .surface none with scheme := hp.theme.scheme } } with
      | some (jh1, hp1) =>
        Sum.inl (some (⟨pc + 1, rest, locs, jh1,
          { hp1 with theme := { hp1.theme.exitFrame with scheme := hp.theme.scheme } }⟩ : UmTcrState))
      | none => Sum.inr none
    else Sum.inr none) = _
  rw [hDesc, beq_self_eq_true]
  dsimp only
  rw [hContent]
  rfl

private theorem umTcr_stepInvokeStatic_animatedContent
    (disp : UmTcrDispatcher) (pc : Nat) (tsAddr : Nat) (showList : Bool)
    (a2 a3 a4 a5 a6 a7 a8 a11 a12 : UmTcrVal) (contentLam : UmTcrExt)
    (rest : List UmTcrVal) (locs : Nat → UmTcrVal)
    (jh jh' : Jvm.JvmHeap UmTcrExt) (hp hp' : UmTcrHeap)
    {desc : String} (hDesc : desc = umTcrAnimatedContentDesc)
    (hRead : jh.readField? (.heapRef tsAddr) "current" = some (.boxedBool showList))
    (hContent : disp.runComposableFn contentLam [.i32 (if showList then 1 else 0), .ext .composer, .i32 0] jh hp =
      some (jh', hp')) :
    Jvm.stepInvokeStaticGeneric (umTcrMkHooks disp)
      ⟨pc, a12 :: a11 :: .ext .composer :: .ext contentLam :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 ::
           .null :: .heapRef tsAddr :: rest,
        locs, jh, hp⟩
      "com/alexvanyo/composelife/ui/util/AnimatedContentKt" "AnimatedContent" desc =
      .inl (some ⟨pc + 1, rest, locs, jh', hp'⟩) := by
  change (if (desc == umTcrAnimatedContentDesc) = true then
      match (some ([] : List UmTcrModOp)), jh.readField? (.heapRef tsAddr) "current" with
      | some modOps, some (.boxedBool sl)
      | some modOps, some (.ext (.boxedBool sl)) =>
        let hp0 := { hp with theme := umTcrApplyModOps hp.theme modOps }
        match disp.runComposableFn contentLam [.i32 (if sl then 1 else 0), .ext .composer, .i32 0] jh hp0 with
        | some (jh1, hp1) =>
          let trEnd := umTcrExitModOps hp1.theme modOps.length
          Sum.inl (some (⟨pc + 1, rest, locs, jh1, { hp1 with theme := trEnd }⟩ : UmTcrState))
        | none => Sum.inr none
      | _, _ => Sum.inr none
    else Sum.inr none) = _
  rw [hDesc, beq_self_eq_true, hRead]
  dsimp only [umTcrApplyModOps, umTcrExitModOps]
  rw [hContent]
  simp only [List.length_nil, umTcrExitModOps, ↓reduceIte]

private theorem umTcr_stepInvokeStatic_dropdownMenuItem_def500
    (disp : UmTcrDispatcher) (pc : Nat) (textLam : UmTcrExt)
    (onClick leadIcon trailIcon colors padVal interVal chVal : UmTcrVal) (enabledI : UInt32)
    (rest : List UmTcrVal) (locs : Nat → UmTcrVal)
    (jh jh' : Jvm.JvmHeap UmTcrExt) (hp hp' : UmTcrHeap)
    {desc : String} (hDesc : desc = umTcrDropdownMenuItemDesc)
    (hText : disp.runComposableFn textLam [.ext .composer, .i32 0] jh
      { hp with currentEnabled := hp.currentEnabled } = some (jh', hp')) :
    Jvm.stepInvokeStaticGeneric (umTcrMkHooks disp)
      ⟨pc, .i32 500 :: chVal :: .ext .composer :: interVal :: padVal :: colors :: .i32 enabledI ::
           trailIcon :: leadIcon :: .null :: onClick :: .ext textLam :: rest,
        locs, jh, hp⟩
      "androidx/compose/material3/SkikoMenu_skikoKt" "DropdownMenuItem" desc =
      .inl (some ⟨pc + 1, rest, locs, jh', { hp' with currentEnabled := hp.currentEnabled }⟩) := by
  change (if (desc == umTcrDropdownMenuItemDesc) = true then
      match disp.runComposableFn textLam [.ext .composer, .i32 0] jh
        { hp with currentEnabled := hp.currentEnabled && true } with
      | some (jh1, hp1) =>
        Sum.inl (some (⟨pc + 1, rest, locs, jh1, { hp1 with currentEnabled := hp.currentEnabled }⟩ : UmTcrState))
      | none => Sum.inr none
    else Sum.inr none) = _
  rw [hDesc, beq_self_eq_true]
  simp only [Bool.and_true, ↓reduceIte]
  rw [hText]

private theorem umTcr_stepInvokeStatic_compLocalProvider_localBg
    (disp : UmTcrDispatcher) (pc : Nat) (ch : UInt32) (contentFn : UmTcrExt) (c : UInt64)
    (rest : List UmTcrVal) (locs : Nat → UmTcrVal)
    (jh jh' : Jvm.JvmHeap UmTcrExt) (hp hp' : UmTcrHeap)
    {desc : String}
    (hDesc : desc = "(Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V")
    (hContent :
      let r? := umTcrLookupColorRole hp.fetchedColorRoles c
      disp.runComposableFn contentFn [.ext .composer, .i32 0] jh
        { hp with theme := umTcrSetLocalBg hp.theme r? c, lastProvidedLocalBg := some (r?, c) } =
        some (jh', hp')) :
    Jvm.stepInvokeStaticGeneric (umTcrMkHooks disp)
      ⟨pc, .i32 ch :: .ext .composer :: .ext contentFn :: .ext (.providedLocalBg c) :: rest,
        locs, jh, hp⟩
      "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider" desc =
      .inl (some ⟨pc + 1, rest, locs, jh', hp'⟩) := by
  change (if (desc == "(Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V") = true then
      let r? := umTcrLookupColorRole hp.fetchedColorRoles c
      match disp.runComposableFn contentFn [.ext .composer, .i32 0] jh
        { hp with theme := umTcrSetLocalBg hp.theme r? c, lastProvidedLocalBg := some (r?, c) } with
      | some (jh1, hp1) => Sum.inl (some (⟨pc + 1, rest, locs, jh1, hp1⟩ : UmTcrState))
      | none => Sum.inr none
    else Sum.inr none) = _
  rw [hDesc, beq_self_eq_true]
  dsimp only at hContent ⊢
  rw [hContent]
  rfl

private def umTcrBaseHooks : Jvm.JvmHooks UmTcrExt UmTcrHeap :=
  umTcrMkHooks {}

private def umTcrRecordDeferred (target : String) (caps callArgs : List UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    Option (Jvm.JvmHeap UmTcrExt × UmTcrHeap) :=
  some (jh, { hp with deferredCalls := hp.deferredCalls ++ [(target.utf8ByteSize, caps ++ callArgs, hp.theme)] })

private def umTcrRunLeafComposable (fn : UmTcrExt) (callArgs : List UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    Option (Jvm.JvmHeap UmTcrExt × UmTcrHeap) :=
  match fn with
  | .runLabeledSwitch label checked enabled =>
    let args : List UmTcrVal :=
      [.str label, .i32 (if checked then 1 else 0), .ext (.lambdaVal "onCheckedChange" []),
       .ext (.modifier []), .i32 (if enabled then 1 else 0), .ext .interactionSource,
       .ext .composer, .i32 0, .i32 0]
    umTcrEvalVoid umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog args jh hp
  | .runLocalBgSurfaceLabeledSwitch label checked enabled =>
    let hpSurf := { hp with theme := hp.theme.enterLocalBgSurface }
    let args : List UmTcrVal :=
      [.str label, .i32 (if checked then 1 else 0), .ext (.lambdaVal "onCheckedChange" []),
       .ext (.modifier []), .i32 (if enabled then 1 else 0), .ext .interactionSource,
       .ext .composer, .i32 0, .i32 0]
    match umTcrEvalVoid umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog args jh hpSurf with
    | some (jh', hp') => some (jh', { hp' with theme := hp'.theme.exitFrame })
    | none => none
  | .composableLambda target caps | .lambdaVal target caps =>
    match target.utf8ByteSize, caps, callArgs with
    | 21, [], _ =>
      if target == "LabeledSlider$overlay" then
        umTcrEvalVoid umTcrBaseHooks 80
          ComposableSingletons_LabeledSliderKt__get_lambda_1992538633__lambda_0_prog callArgs jh hp
      else none
    | 171, [lblV], [compV, chV] =>
      umTcrEvalVoid umTcrBaseHooks 100 LabeledSliderKt_LabeledSlider_lambda_4_prog
        [lblV, compV, chV] jh hp
    | 223, [lblV], [compV, chV] =>
      umTcrEvalVoid umTcrBaseHooks 100 EditableSliderKt_EditableSlider_lambda_3_2_prog
        [lblV, .ext .unitObj, compV, chV] jh hp
    | 224, [stV], [compV, chV] =>
      umTcrEvalVoid umTcrBaseHooks 100 EditableSliderKt_EditableSlider_lambda_3_3_prog
        [stV, compV, chV] jh hp
    | 233, [optV], [compV, chV] =>
      umTcrEvalVoid umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog
        [optV, compV, chV] jh hp
    -- Compositional boundaries recorded with exact captured args & live `SoundThemeTrack`
    -- for chained real-bytecode verification (eliminating multi-layer nested kernel blowup).
    | 229, _, _ | 181, _, _ | 345, _, _ | 331, _, _ | 356, _, _ | 209, _, _ | 238, _, _ =>
      umTcrRecordDeferred target caps callArgs jh hp
    | _, _, _ => none
  | _ => none

private def umTcrToSliderValHooks : Jvm.JvmHooks UmTcrExt UmTcrHeap :=
  umTcrMkHooks { runToSliderVal := umTcrEvalVal umTcrBaseHooks 60 LabeledSliderKt_toSlider_prog }

private def umTcrLayer1Disp : UmTcrDispatcher :=
  { runGetLightColorScheme := umTcrEvalVal umTcrBaseHooks 100 Theme_nonAndroidKt_getLightColorScheme_prog
    runGetDarkColorScheme := umTcrEvalVal umTcrBaseHooks 100 Theme_nonAndroidKt_getDarkColorScheme_prog
    runStepsToTickFractions := umTcrEvalVal umTcrBaseHooks 60 LabeledSliderKt_stepsToTickFractions_prog
    runToSliderVal := umTcrEvalVal umTcrBaseHooks 60 LabeledSliderKt_toSlider_prog
    runToSliderRange := umTcrEvalVal umTcrToSliderValHooks 80 LabeledSliderKt_toSlider_1_prog
    runComposableFn := umTcrRunLeafComposable }

private def umTcrLayer1Hooks : Jvm.JvmHooks UmTcrExt UmTcrHeap :=
  umTcrMkHooks umTcrLayer1Disp

private def umTcrRunLayer2Composable (fn : UmTcrExt) (callArgs : List UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    Option (Jvm.JvmHeap UmTcrExt × UmTcrHeap) :=
  match umTcrRunLeafComposable fn callArgs jh hp with
  | some res => some res
  | none =>
    match fn with
    | .runListDetailPaneScaffoldSinglePane listLabel detailLabel =>
      let args : List UmTcrVal :=
        [.i32 1, .i32 0,
         .ext (.runLabeledSwitch listLabel true true),
         .ext (.runLabeledSwitch detailLabel false true),
         .ext (.lambdaVal "onBack" []), .ext (.modifier []),
         .ext .composer, .i32 0, .i32 0]
      umTcrEvalVoid umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog args jh hp
    | .composableLambda target caps | .lambdaVal target caps =>
      match target.utf8ByteSize, caps, callArgs with
      | 205, [stFn], [compV, chV] =>
        if target.toUTF8.get! 118 == 51 then
          umTcrEvalVoid umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
            [stFn, compV, chV] jh hp
        else
          umTcrEvalVoid umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog
            [stFn, compV, chV] jh hp
      | _, _, _ => none
    | _ => none

private def umTcrLayer2Disp : UmTcrDispatcher :=
  { runGetLightColorScheme := umTcrEvalVal umTcrBaseHooks 100 Theme_nonAndroidKt_getLightColorScheme_prog
    runGetDarkColorScheme := umTcrEvalVal umTcrBaseHooks 100 Theme_nonAndroidKt_getDarkColorScheme_prog
    runColorScheme := umTcrEvalVal umTcrLayer1Hooks 120 ComposeLifeTheme_colorScheme_prog
    runComposableFn := umTcrRunLayer2Composable }

private def umTcrLayer2Hooks : Jvm.JvmHooks UmTcrExt UmTcrHeap :=
  umTcrMkHooks umTcrLayer2Disp

private def umTcrRunLayer3Composable (fn : UmTcrExt) (callArgs : List UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    Option (Jvm.JvmHeap UmTcrExt × UmTcrHeap) :=
  match umTcrRunLayer2Composable fn callArgs jh hp with
  | some res => some res
  | none =>
    match fn with
    | .composableLambda target caps | .lambdaVal target caps =>
      match target.utf8ByteSize, caps, callArgs with
      | 171, [darkV, contentV], [compV, chV] =>
        umTcrEvalVoid umTcrLayer2Hooks 160 ThemeKt_ComposeLifeTheme_lambda_1_prog
          [darkV, contentV, compV, chV] jh hp
      | 211, [detFn], [compV, chV] =>
        umTcrEvalVoid umTcrLayer2Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog
          [detFn, compV, chV] jh hp
      | 207, [fn], [compV, chV] =>
        if target.toUTF8.get! 122 == 48 then
          umTcrEvalVoid umTcrLayer2Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog
            [fn, compV, chV] jh hp
        else
          umTcrEvalVoid umTcrLayer2Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog
            [fn, compV, chV] jh hp
      | _, _, _ => none
    | _ => none

private def umTcrLayer3Disp : UmTcrDispatcher :=
  { runGetLightColorScheme := umTcrEvalVal umTcrBaseHooks 100 Theme_nonAndroidKt_getLightColorScheme_prog
    runGetDarkColorScheme := umTcrEvalVal umTcrBaseHooks 100 Theme_nonAndroidKt_getDarkColorScheme_prog
    runColorScheme := umTcrEvalVal umTcrLayer1Hooks 120 ComposeLifeTheme_colorScheme_prog
    runComposableFn := umTcrRunLayer3Composable }

private def umTcrLayer3Hooks : Jvm.JvmHooks UmTcrExt UmTcrHeap :=
  umTcrMkHooks umTcrLayer3Disp

private theorem umTcrEvalVoid_eq_of_runJvmResFast
    {hooks : Jvm.JvmHooks UmTcrExt UmTcrHeap} {fuel : Nat}
    {prog : List Jvm.JvmInstr} {args : List UmTcrVal}
    {jh : Jvm.JvmHeap UmTcrExt} {hp : UmTcrHeap}
    {ret : UmTcrVal} {endSt : UmTcrState}
    (h : Jvm.runJvmResFast hooks fuel prog 0 prog
          (umTcrInitState (umTcrArgsToSlots 0 args) hp jh) = some (ret, endSt)) :
    umTcrEvalVoid hooks fuel prog args jh hp = some (endSt.jvmHeap, endSt.heap) := by
  unfold umTcrEvalVoid
  rw [h]

private theorem umTcrEvalVoid_of_map
    {hooks : Jvm.JvmHooks UmTcrExt UmTcrHeap} {fuel : Nat}
    {prog : List Jvm.JvmInstr} {args : List UmTcrVal}
    {jh : Jvm.JvmHeap UmTcrExt} {hp : UmTcrHeap}
    {ret : UmTcrVal} {jhEnd : Jvm.JvmHeap UmTcrExt} {hpEnd : UmTcrHeap}
    (h : (Jvm.runJvmResFast hooks fuel prog 0 prog
            (umTcrInitState (umTcrArgsToSlots 0 args) hp jh)).map
          (fun p => (p.1, p.2.jvmHeap, p.2.heap)) = some (ret, jhEnd, hpEnd)) :
    umTcrEvalVoid hooks fuel prog args jh hp = some (jhEnd, hpEnd) := by
  unfold umTcrEvalVoid
  cases hr : Jvm.runJvmResFast hooks fuel prog 0 prog
      (umTcrInitState (umTcrArgsToSlots 0 args) hp jh) with
  | none => simp [hr] at h
  | some q =>
    rcases q with ⟨rv, es⟩
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, hj, hh⟩
    exact congrArg some (Prod.ext hj hh)

private theorem umTcrRunLeafComposable_runLabeledSwitch
    (label : String) (checked enabled : Bool) (callArgs : List UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    umTcrRunLeafComposable (.runLabeledSwitch label checked enabled) callArgs jh hp =
      umTcrEvalVoid umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        [.str label, .i32 (if checked then 1 else 0), .ext (.lambdaVal "onCheckedChange" []),
         .ext (.modifier []), .i32 (if enabled then 1 else 0), .ext .interactionSource,
         .ext .composer, .i32 0, .i32 0] jh hp := rfl

private theorem umTcrBindExitFrame
    {x : Option (Jvm.JvmHeap UmTcrExt × UmTcrHeap)}
    {jh' : Jvm.JvmHeap UmTcrExt} {hp' : UmTcrHeap}
    (h : x = some (jh', hp')) :
    (match x with
     | some (a, b) => some (a, { b with theme := b.theme.exitFrame })
     | none => none) =
      some (jh', { hp' with theme := hp'.theme.exitFrame }) := by
  rw [h]

private theorem umTcrRunLeafComposable_runLocalBgSurfaceLabeledSwitch
    (label : String) (checked enabled : Bool) (callArgs : List UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    umTcrRunLeafComposable (.runLocalBgSurfaceLabeledSwitch label checked enabled) callArgs jh hp =
      (match umTcrEvalVoid umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
          [.str label, .i32 (if checked then 1 else 0), .ext (.lambdaVal "onCheckedChange" []),
           .ext (.modifier []), .i32 (if enabled then 1 else 0), .ext .interactionSource,
           .ext .composer, .i32 0, .i32 0] jh { hp with theme := hp.theme.enterLocalBgSurface } with
       | some (a, b) => some (a, { b with theme := b.theme.exitFrame })
       | none => none) := rfl

private theorem umTcrRunLeafComposable_size223
    (target : String) (hSz : target.utf8ByteSize = 223) (lblV compV chV : UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    umTcrRunLeafComposable (.composableLambda target [lblV]) [compV, chV] jh hp =
      umTcrEvalVoid umTcrBaseHooks 100 EditableSliderKt_EditableSlider_lambda_3_2_prog
        [lblV, .ext .unitObj, compV, chV] jh hp := by
  unfold umTcrRunLeafComposable
  dsimp only
  simp only [hSz]

private theorem umTcrRunLeafComposable_size224
    (target : String) (hSz : target.utf8ByteSize = 224) (stV compV chV : UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    umTcrRunLeafComposable (.composableLambda target [stV]) [compV, chV] jh hp =
      umTcrEvalVoid umTcrBaseHooks 100 EditableSliderKt_EditableSlider_lambda_3_3_prog
        [stV, compV, chV] jh hp := by
  unfold umTcrRunLeafComposable
  dsimp only
  simp only [hSz]

private theorem umTcrRunLeafComposable_size233
    (target : String) (hSz : target.utf8ByteSize = 233) (optV compV chV : UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    umTcrRunLeafComposable (.composableLambda target [optV]) [compV, chV] jh hp =
      umTcrEvalVoid umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog
        [optV, compV, chV] jh hp := by
  unfold umTcrRunLeafComposable
  dsimp only
  simp only [hSz]

private theorem umTcrRunLayer2Composable_of_leaf
    {fn : UmTcrExt} {callArgs : List UmTcrVal}
    {jh : Jvm.JvmHeap UmTcrExt} {hp : UmTcrHeap}
    {res : Jvm.JvmHeap UmTcrExt × UmTcrHeap}
    (h : umTcrRunLeafComposable fn callArgs jh hp = some res) :
    umTcrRunLayer2Composable fn callArgs jh hp = some res := by
  unfold umTcrRunLayer2Composable
  rw [h]

private theorem umTcrRunLayer3Composable_of_layer2
    {fn : UmTcrExt} {callArgs : List UmTcrVal}
    {jh : Jvm.JvmHeap UmTcrExt} {hp : UmTcrHeap}
    {res : Jvm.JvmHeap UmTcrExt × UmTcrHeap}
    (h : umTcrRunLayer2Composable fn callArgs jh hp = some res) :
    umTcrRunLayer3Composable fn callArgs jh hp = some res := by
  unfold umTcrRunLayer3Composable
  rw [h]

private theorem umTcrRunLayer3Composable_size171_twoCap
    (target : String) (hSz : target.utf8ByteSize = 171)
    (darkV contentV compV chV : UmTcrVal) (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    umTcrRunLayer3Composable (.composableLambda target [darkV, contentV]) [compV, chV] jh hp =
      umTcrEvalVoid umTcrLayer2Hooks 160 ThemeKt_ComposeLifeTheme_lambda_1_prog
        [darkV, contentV, compV, chV] jh hp := by
  unfold umTcrRunLayer3Composable umTcrRunLayer2Composable umTcrRunLeafComposable
  dsimp only
  simp only [hSz]

private theorem umTcr_stepInvokeStatic_compLocalProvider_applied
    (disp : UmTcrDispatcher) (pc : Nat) (ch : UInt32) (b : Bool) (contentFn : UmTcrExt)
    (rest : List UmTcrVal) (locs : Nat → UmTcrVal)
    (jh jh' : Jvm.JvmHeap UmTcrExt) (hp hp' : UmTcrHeap)
    (hContent : disp.runComposableFn contentFn [.ext .composer, .i32 0] jh
      { hp with localThemeApplied := b } = some (jh', hp')) :
    Jvm.stepInvokeStaticGeneric (umTcrMkHooks disp)
      ⟨pc, .i32 ch :: .ext .composer :: .ext contentFn :: .ext (.providedApplied b) :: rest,
        locs, jh, hp⟩
      "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider"
      "(Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" =
      .inl (some ⟨pc + 1, rest, locs, jh', hp'⟩) := by
  change (if ("(Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" ==
      "(Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V") = true then
      match disp.runComposableFn contentFn [.ext .composer, .i32 0] jh
        { hp with localThemeApplied := b } with
      | some (jh1, hp1) => Sum.inl (some (⟨pc + 1, rest, locs, jh1, hp1⟩ : UmTcrState))
      | none => Sum.inr none
    else Sum.inr none) = _
  rw [beq_self_eq_true]
  simp only [↓reduceIte, hContent]

private theorem umTcr_stepInvokeVirtual_container_def248
    (disp : UmTcrDispatcher) (pc : Nat)
    (a1 a2 a3 a4 a5 a6 a7 a8 a10 : UmTcrVal)
    (rest : List UmTcrVal) (locs : Nat → UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap)
    {desc : String} (hDesc : desc = umTcrContainerDesc) :
    Jvm.stepInvokeVirtualGeneric (umTcrMkHooks disp)
      ⟨pc, .i32 248 :: a10 :: .ext .composer :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 ::
           .ext .outlinedTextFieldDefaults :: rest,
        locs, jh, hp⟩
      "androidx/compose/material3/OutlinedTextFieldDefaults" "Container-4EFweAY" desc =
      .inl (some ⟨pc + 1, rest, locs, jh, hp⟩) := by
  change (if (desc == umTcrContainerDesc) = true then
      Sum.inl (some (⟨pc + 1, rest, locs, jh, hp⟩ : UmTcrState))
    else Sum.inr none) = _
  rw [hDesc, beq_self_eq_true]
  rfl

private theorem umTcr_stepInvokeStatic_dropdownMenu_exp1_def2044
    (disp : UmTcrDispatcher) (pc : Nat)
    (a1 a3 a4 a5 a6 a9 a10 a13 a14 : UmTcrVal)
    (containerColBits : UInt64) (tonalElev : Float32) (contentLam : UmTcrExt)
    (rest : List UmTcrVal) (locs : Nat → UmTcrVal)
    (jh jh' : Jvm.JvmHeap UmTcrExt) (hp hp' : UmTcrHeap)
    {desc : String} (hDesc : desc = umTcrDropdownMenuDesc)
    (hContent : disp.runComposableFn contentLam [.ext .columnScope, .ext .composer, .i32 0] jh
      { hp with theme := hp.theme.enterOpaqueSurface .surfaceContainer } = some (jh', hp')) :
    Jvm.stepInvokeStaticGeneric (umTcrMkHooks disp)
      ⟨pc, .i32 2044 :: a14 :: a13 :: .ext .composer :: .ext contentLam :: a10 :: a9 ::
           .f32 tonalElev :: .i64 containerColBits :: a6 :: a5 :: a4 :: a3 :: .null :: a1 :: .i32 1 :: rest,
        locs, jh, hp⟩
      "androidx/compose/material3/SkikoMenu_skikoKt" "DropdownMenu-IlH_yew" desc =
      .inl (some ⟨pc + 1, rest, locs, jh', { hp' with theme := hp'.theme.exitFrame }⟩) := by
  change (if (desc == umTcrDropdownMenuDesc) = true then
      match disp.runComposableFn contentLam [.ext .columnScope, .ext .composer, .i32 0] jh
        { hp with theme := hp.theme.enterOpaqueSurface .surfaceContainer } with
      | some (jh1, hp1) =>
        Sum.inl (some (⟨pc + 1, rest, locs, jh1, { hp1 with theme := hp1.theme.exitFrame }⟩ : UmTcrState))
      | none => Sum.inr none
    else Sum.inr none) = _
  rw [hDesc, beq_self_eq_true]
  simp only [↓reduceIte, hContent]

/-! ### Section 2: Soundness Bridge Lemmas (Opaque Role & Tonal Surface -> Exact WCAG 2.1 AA) -/

private theorem umTcr_m3Default_role_opaque (darkTheme : Bool) (r : M3ColorRole) :
    (composeColorToRgba ((m3DefaultColorScheme darkTheme).colorOfRole r)).a = 255 := by
  cases darkTheme <;> cases r <;> rfl

/-- Any enabled `SoundEmittedText` on an opaque M3 role frame of `m3DefaultColorScheme darkTheme`
    with a compatible `(bgRole, fgRole)` pair satisfies BOTH `roleSound = true` AND exact
    `wcagAA = true` for all font sizes and weights. -/
private theorem umTcr_opaqueRole_roleSound_and_wcagAA
    (darkTheme : Bool) (label : String) (bgRole fgRole : M3ColorRole)
    (hCompat : m3RoleCompatible bgRole fgRole = true)
    (fontSizeSp : Nat) (isBold : Bool) :
    SoundEmittedText.roleSound
      { label := label
        bg := .m3OpaqueRole bgRole ((m3DefaultColorScheme darkTheme).colorOfRole bgRole)
        fgRole := some fgRole
        fgColor := (m3DefaultColorScheme darkTheme).colorOfRole fgRole
        enabled := true
        ancestorOpaque := true
        fontSizeSp := fontSizeSp
        isBold := isBold } = true ∧
    SoundEmittedText.wcagAA
      { label := label
        bg := .m3OpaqueRole bgRole ((m3DefaultColorScheme darkTheme).colorOfRole bgRole)
        fgRole := some fgRole
        fgColor := (m3DefaultColorScheme darkTheme).colorOfRole fgRole
        enabled := true
        ancestorOpaque := true
        fontSizeSp := fontSizeSp
        isBold := isBold } = true := by
  have hBgOp : (composeColorToRgba ((m3DefaultColorScheme darkTheme).colorOfRole bgRole)).a = 255 :=
    umTcr_m3Default_role_opaque darkTheme bgRole
  have hFgOp : (composeColorToRgba ((m3DefaultColorScheme darkTheme).colorOfRole fgRole)).a = 255 :=
    umTcr_m3Default_role_opaque darkTheme fgRole
  have hWcag := m3DefaultColorScheme_roleCompatible_wcagAA darkTheme bgRole fgRole hCompat fontSizeSp isBold
  constructor
  · simp [SoundEmittedText.roleSound, BgProvenance.role?, hCompat]
  · simp only [SoundEmittedText.wcagAA, BgProvenance.concreteRgba?, hBgOp, hFgOp,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, bne_self_eq_false]
    exact hWcag

/-- Any enabled `SoundEmittedText` on a tonal-elevated `.surface` (`a ≤ 39`, covering `0.dp..12.dp+`)
    of `m3DefaultColorScheme darkTheme` with foreground `onSurface` or `onSurfaceVariant` satisfies
    BOTH `roleSound = true` AND exact `wcagAA = true` for all font sizes and weights. -/
private theorem umTcr_tonalSurface_roleSound_and_wcagAA
    (darkTheme : Bool) (label : String) (a : Nat) (ha : a ≤ 39)
    (isVariant : Bool) (fontSizeSp : Nat) (isBold : Bool) :
    let fgRole : M3ColorRole := if isVariant then .onSurfaceVariant else .onSurface
    SoundEmittedText.roleSound
      { label := label
        bg := .m3TonalSurface (m3DefaultColorScheme darkTheme).surface (m3DefaultColorScheme darkTheme).surfaceTint a
        fgRole := some fgRole
        fgColor := (m3DefaultColorScheme darkTheme).colorOfRole fgRole
        enabled := true
        ancestorOpaque := true
        fontSizeSp := fontSizeSp
        isBold := isBold } = true ∧
    SoundEmittedText.wcagAA
      { label := label
        bg := .m3TonalSurface (m3DefaultColorScheme darkTheme).surface (m3DefaultColorScheme darkTheme).surfaceTint a
        fgRole := some fgRole
        fgColor := (m3DefaultColorScheme darkTheme).colorOfRole fgRole
        enabled := true
        ancestorOpaque := true
        fontSizeSp := fontSizeSp
        isBold := isBold } = true := by
  intro fgRole
  have hSurfOp : (composeColorToRgba (m3DefaultColorScheme darkTheme).surface).a = 255 :=
    umTcr_m3Default_role_opaque darkTheme .surface
  have hOnSurfOp : (composeColorToRgba (m3DefaultColorScheme darkTheme).onSurface).a = 255 :=
    umTcr_m3Default_role_opaque darkTheme .onSurface
  have hOnSurfVarOp : (composeColorToRgba (m3DefaultColorScheme darkTheme).onSurfaceVariant).a = 255 :=
    umTcr_m3Default_role_opaque darkTheme .onSurfaceVariant
  have hTonal := m3DefaultColorScheme_tonalElevation_wcagAA darkTheme a ha fontSizeSp isBold
  have hCompat : m3RoleCompatible .surface fgRole = true := by
    cases isVariant <;> rfl
  constructor
  · simp [SoundEmittedText.roleSound, BgProvenance.role?, ha, hCompat]
  · cases isVariant
    · simp only [fgRole, SoundEmittedText.wcagAA, BgProvenance.concreteRgba?, M3ColorSchemeModel.colorOfRole,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha, hSurfOp, hOnSurfOp,
        decide_true, Bool.and_true, beq_self_eq_true, bne_self_eq_false]
      exact hTonal.1
    · simp only [fgRole, SoundEmittedText.wcagAA, BgProvenance.concreteRgba?, M3ColorSchemeModel.colorOfRole,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha, hSurfOp, hOnSurfVarOp,
        decide_true, Bool.and_true, beq_self_eq_true, bne_self_eq_false]
      exact hTonal.2

/-- Exact WCAG 2.1 AA for `TextField` error state (`error` on `surfaceContainerHighest`)
    in both Light (`5.04:1`) and Dark (`7.18:1`) Material 3 default themes. -/
private theorem umTcr_errorOnSurfaceContainerHighest_text_wcagAA
    (darkTheme : Bool) (label : String) :
    SoundEmittedText.wcagAA
      { label := label
        bg := .m3OpaqueRole .surfaceContainerHighest (m3DefaultColorScheme darkTheme).surfaceContainerHighest
        fgRole := some .error
        fgColor := (m3DefaultColorScheme darkTheme).error
        enabled := true
        ancestorOpaque := true
        fontSizeSp := 14
        isBold := false } = true := by
  have hBgOp : (composeColorToRgba (m3DefaultColorScheme darkTheme).surfaceContainerHighest).a = 255 :=
    umTcr_m3Default_role_opaque darkTheme .surfaceContainerHighest
  have hFgOp : (composeColorToRgba (m3DefaultColorScheme darkTheme).error).a = 255 :=
    umTcr_m3Default_role_opaque darkTheme .error
  have h45 : wcagContrastExactMeets
      (composeColorToRgba (m3DefaultColorScheme darkTheme).error)
      (composeColorToRgba (m3DefaultColorScheme darkTheme).surfaceContainerHighest)
      45 10 = true := by cases darkTheme <;> decide
  have hAA := wcagContrastExactMeets_45_implies_wcagAAMeets _ _ h45 14 false
  simp only [SoundEmittedText.wcagAA, BgProvenance.concreteRgba?, hBgOp, hFgOp,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, bne_self_eq_false]
  exact hAA

/-- Exact WCAG 2.1 AA for Material 3 `FilledTextFieldTokens.getFocusLabelColor`
    (`primary` on `surfaceContainerHighest`) in both Light (`4.97:1`) and Dark (`7.20:1`)
    Material 3 default themes (focused `TextField` label state in `EditableSlider`). -/
theorem umTcr_primaryOnSurfaceContainerHighest_text_wcagAA
    (darkTheme : Bool) (label : String) :
    SoundEmittedText.wcagAA
      { label := label
        bg := .m3OpaqueRole .surfaceContainerHighest (m3DefaultColorScheme darkTheme).surfaceContainerHighest
        fgRole := some .primary
        fgColor := (m3DefaultColorScheme darkTheme).primary
        enabled := true
        ancestorOpaque := true
        fontSizeSp := 14
        isBold := false } = true := by
  have hBgOp : (composeColorToRgba (m3DefaultColorScheme darkTheme).surfaceContainerHighest).a = 255 :=
    umTcr_m3Default_role_opaque darkTheme .surfaceContainerHighest
  have hFgOp : (composeColorToRgba (m3DefaultColorScheme darkTheme).primary).a = 255 :=
    umTcr_m3Default_role_opaque darkTheme .primary
  have h45 : wcagContrastExactMeets
      (composeColorToRgba (m3DefaultColorScheme darkTheme).primary)
      (composeColorToRgba (m3DefaultColorScheme darkTheme).surfaceContainerHighest)
      45 10 = true := by cases darkTheme <;> decide
  have hAA := wcagContrastExactMeets_45_implies_wcagAAMeets _ _ h45 14 false
  simp only [SoundEmittedText.wcagAA, BgProvenance.concreteRgba?, hBgOp, hFgOp,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, bne_self_eq_false]
  exact hAA

private def umTcrTrackOnBg (s : M3ColorSchemeModel) (bg : BgProvenance)
    (cRole : M3ColorRole) (cCol : UInt64) : SoundThemeTrack :=
  { scheme := s
    frames :=
      [ { bg := bg
          contentRole := cRole
          contentColor := cCol
          ancestorOpaque := true
          boxHasDrawnSibling := false } ]
    emittedTexts := [] }

private def umTcrTrackOnRole (s : M3ColorSchemeModel) (bgRole cRole : M3ColorRole) : SoundThemeTrack :=
  umTcrTrackOnBg s (.m3OpaqueRole bgRole (s.colorOfRole bgRole)) cRole (s.colorOfRole cRole)

private def umTcrTrackOnTonalSurface (s : M3ColorSchemeModel) (a : Nat) : SoundThemeTrack :=
  umTcrTrackOnBg s (.m3TonalSurface s.surface s.surfaceTint a) .onSurface s.onSurface

/-! ### Section 3.1: `ComposeLifeTheme` End-to-End Bytecode -> `MaterialTheme` -> Real `Surface` -> `LabeledSwitch`

`MaterialTheme` ONLY installs `CompositionLocal`s (`scheme := s`) and paints ZERO background/surface
(preserving `st.heap.theme.frames` unchanged). Accordingly:
- `umTcr_neg_composeLifeTheme_withoutSurface_fails` proves that bare `ComposeLifeTheme { LabeledSwitch(...) }`
  with `frames = []` (no `Surface`) actively fails (`allTextsRoleSound = false ∧ allTextsWcagAA = false`).
- `umTcr_composeLifeTheme_endToEnd_wcagAA` proves that `ComposeLifeTheme` wrapping a real `Surface`
  (via `ListDetailPaneScaffold`, which executes real lifted `Surface-T9BRK9s` bytecode, matching
  `ComposeLifeApp`'s `ComposeLifeTheme { Surface { ... } }` root) produces `allTextsRoleSound = true`
  and exact `allTextsWcagAA = true` for both Light and Dark themes. -/

private def umTcrMovableListTarget : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt.ListDetailPaneScaffold$lambda$3$0:(Landroidx/compose/runtime/State;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def umTcrMovableDetailTarget : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt.ListDetailPaneScaffold$lambda$4$0:(Landroidx/compose/runtime/State;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def umTcrLd1PaneArgs6 (showList : Bool) (listLabel detailLabel : String) : List UmTcrVal :=
  [.i32 0, .ext .anchoredDraggableState, .ext .navTransitionIdle, .i32 (if showList then 1 else 0),
   .ext (.composableLambda umTcrMovableListTarget [.ext (.stateFn (.runLabeledSwitch listLabel true true))]),
   .ext (.composableLambda umTcrMovableDetailTarget [.ext (.stateFn (.runLabeledSwitch detailLabel false true))]),
   .f32 (Jvm.i32ToFloat32 200), .ext .composer, .i32 0]

private def umTcrLd1PaneArgs62 (showList : Bool) (listLabel detailLabel : String) : List UmTcrVal :=
  [.ext (.composableLambda umTcrMovableListTarget [.ext (.stateFn (.runLabeledSwitch listLabel true true))]),
   .ext (.composableLambda umTcrMovableDetailTarget [.ext (.stateFn (.runLabeledSwitch detailLabel false true))]),
   .i32 (if showList then 1 else 0), .ext .composer, .i32 0]

private theorem umTcr_labeledSwitch_drop470 :
    LabeledSwitchKt_LabeledSwitch_prog.drop 470 =
      .invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" umTcrTextDesc ::
      LabeledSwitchKt_LabeledSwitch_prog.drop 471 := rfl

private def umTcrLsTailLocals (label : String) (checked enabled : Bool) (modOps : List UmTcrModOp) :
    List (Nat × UmTcrVal) :=
  [(0, .str label), (1, .i32 (if checked then 1 else 0)),
   (2, .ext (.lambdaVal "onCheckedChange" [])), (3, .ext (.modifier modOps)),
   (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
   (6, .ext .composer), (7, .i32 0), (8, .i32 0), (9, .i32 149796),
   (16, .ext .composer), (22, .ext .composer), (29, .ext .composer),
   (35, .ext .composer), (38, .ext .composer)]

private theorem umTcr_labeledSwitch_phase1
    (hp0 : UmTcrHeap) (objs : Array (Jvm.HeapObj UmTcrExt))
    (label : String) (checked enabled : Bool) (modOps : List UmTcrModOp) :
    let jh0 : Jvm.JvmHeap UmTcrExt := { objects := objs, statics := [] }
    let hpMid : UmTcrHeap :=
      { hp0 with
        theme := umTcrApplyModOps hp0.theme modOps
        nodeModDepthStack := (0 + modOps.length) :: hp0.nodeModDepthStack }
    (Jvm.stepFastN umTcrBaseHooks 392 650 LabeledSwitchKt_LabeledSwitch_prog 0
        LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 (if checked then 1 else 0)),
           (2, .ext (.lambdaVal "onCheckedChange" [])), (3, .ext (.modifier modOps)),
           (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          hp0 jh0)).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 (umTcrLsTailLocals label checked enabled modOps).map (fun q => p.2.2.2.locals q.1))) =
    some (258, 470, LabeledSwitchKt_LabeledSwitch_prog.drop 470, 470,
      [.i32 262140, .i32 0, .i32 4, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
       .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0,
       .ext (.modifier []), .str label],
      jh0, hpMid,
      (umTcrLsTailLocals label checked enabled modOps).map Prod.snd) := by
  intro jh0 hpMid
  cases checked <;> cases enabled <;> jvm_rfl

private theorem umTcr_labeledSwitch_phase2
    (hpBase : UmTcrHeap) (trAfterText : SoundThemeTrack) (d : Nat)
    (objs : Array (Jvm.HeapObj UmTcrExt))
    (label : String) (checked enabled : Bool) (modOps : List UmTcrModOp)
    (rest : Nat → UmTcrVal) :
    let jh0 : Jvm.JvmHeap UmTcrExt := { objects := objs, statics := [] }
    let hpAfter : UmTcrHeap :=
      { hpBase with theme := trAfterText, nodeModDepthStack := d :: hpBase.nodeModDepthStack }
    (Jvm.runJvmResFast umTcrBaseHooks 257 LabeledSwitchKt_LabeledSwitch_prog 471
        (LabeledSwitchKt_LabeledSwitch_prog.drop 471)
        ⟨471, [], umTcrOverrideLocals (umTcrLsTailLocals label checked enabled modOps) rest,
         jh0, hpAfter⟩).map
      (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
    some (.unit, jh0, { hpBase with theme := umTcrExitModOps trAfterText d }) := by
  intro jh0 hpAfter
  cases checked <;> cases enabled <;> jvm_rfl

private theorem umTcr_labeledSwitch_runJvmResFast
    (hp0 : UmTcrHeap) (objs : Array (Jvm.HeapObj UmTcrExt))
    (label : String) (checked enabled : Bool) (modOps : List UmTcrModOp) :
    let jh0 : Jvm.JvmHeap UmTcrExt := { objects := objs, statics := [] }
    let trAfter := umTcrExitModOps
      ((umTcrApplyModOps hp0.theme modOps).recordText label none none hp0.currentEnabled 14 false)
      modOps.length
    ∃ endSt,
      Jvm.runJvmResFast umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog 0
        LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 (if checked then 1 else 0)),
           (2, .ext (.lambdaVal "onCheckedChange" [])), (3, .ext (.modifier modOps)),
           (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          hp0 jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = jh0 ∧
      endSt.heap = { hp0 with theme := trAfter } := by
  intro jh0 trAfter
  have h1 := umTcr_labeledSwitch_phase1 hp0 objs label checked enabled modOps
  cases hs : Jvm.stepFastN umTcrBaseHooks 392 650 LabeledSwitchKt_LabeledSwitch_prog 0
      LabeledSwitchKt_LabeledSwitch_prog
      (umTcrInitState
        [(0, .str label), (1, .i32 (if checked then 1 else 0)),
         (2, .ext (.lambdaVal "onCheckedChange" [])), (3, .ext (.modifier modOps)),
         (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
         (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
        hp0 jh0) with
  | none =>
    dsimp only [jh0] at hs
    simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, nextInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      dsimp only [jh0] at hs
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHpMid, hLocs⟩
      have hLocEq : mlocs = umTcrOverrideLocals (umTcrLsTailLocals label checked enabled modOps) mlocs :=
        umTcr_eq_overrideLocals _ mlocs hLocs
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrBaseHooks 392 650
        LabeledSwitchKt_LabeledSwitch_prog 0 LabeledSwitchKt_LabeledSwitch_prog _ _ _ _ _ hs
      let hpMid : UmTcrHeap :=
        { hp0 with
          theme := umTcrApplyModOps hp0.theme modOps
          nodeModDepthStack := (0 + modOps.length) :: hp0.nodeModDepthStack }
      have hStep470 := Jvm.runJvmResFast_invokestatic_step umTcrBaseHooks (f := 257)
        (prog := LabeledSwitchKt_LabeledSwitch_prog) (pc := 470) (pc0 := 470)
        (rest := LabeledSwitchKt_LabeledSwitch_prog.drop 471)
        (umTcr_stepInvokeStatic_text {} 470 label (.ext (.modifier [])) [] 0
          .null (.i64 0) .null .null .null (.i64 0) .null .null (.i64 0)
          (.i32 0) (.i32 0) (.i32 0) (.i32 0) .null .null (.i32 4) (.i32 0) 262140
          [] mlocs jh0 hpMid rfl rfl (by decide) (by decide))
      let trAfterText := (umTcrApplyModOps hp0.theme modOps).recordText label none none hp0.currentEnabled 14 false
      let hpAfter : UmTcrHeap :=
        { hp0 with theme := trAfterText, nodeModDepthStack := (0 + modOps.length) :: hp0.nodeModDepthStack }
      have hStep470' :
          Jvm.runJvmResFast umTcrBaseHooks 258 LabeledSwitchKt_LabeledSwitch_prog 470
            (.invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" umTcrTextDesc ::
              LabeledSwitchKt_LabeledSwitch_prog.drop 471)
            ⟨470,
             [.i32 262140, .i32 0, .i32 4, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
              .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0,
              .ext (.modifier []), .str label],
             mlocs, jh0, hpMid⟩ =
          Jvm.runJvmResFast umTcrBaseHooks 257 LabeledSwitchKt_LabeledSwitch_prog 471
            (LabeledSwitchKt_LabeledSwitch_prog.drop 471)
            ⟨471, [], mlocs, jh0, hpAfter⟩ := by
        simpa [umTcrApplyModOps, umTcrExitModOps, hpAfter, hpMid, trAfterText] using hStep470
      have hMap :
          (Jvm.runJvmResFast umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog 0
              LabeledSwitchKt_LabeledSwitch_prog
              (umTcrInitState
                [(0, .str label), (1, .i32 (if checked then 1 else 0)),
                 (2, .ext (.lambdaVal "onCheckedChange" [])), (3, .ext (.modifier modOps)),
                 (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
                 (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
                hp0 jh0)).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
            some (.unit, jh0, { hp0 with theme := trAfter }) := by
        rw [hFast, hJh, hHpMid, umTcr_labeledSwitch_drop470, hStep470']
        have hStEq : (⟨471, [], mlocs, jh0, hpAfter⟩ : UmTcrState) =
            ⟨471, [], umTcrOverrideLocals (umTcrLsTailLocals label checked enabled modOps) mlocs, jh0, hpAfter⟩ :=
          congrArg (fun l => (⟨471, [], l, jh0, hpAfter⟩ : UmTcrState)) hLocEq
        rw [hStEq]
        have hP2 := umTcr_labeledSwitch_phase2 hp0 trAfterText (0 + modOps.length) objs label checked enabled modOps mlocs
        simpa [jh0, hpAfter, trAfter, trAfterText, Nat.zero_add] using hP2
      cases hr : Jvm.runJvmResFast umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog 0
          LabeledSwitchKt_LabeledSwitch_prog
          (umTcrInitState
            [(0, .str label), (1, .i32 (if checked then 1 else 0)),
             (2, .ext (.lambdaVal "onCheckedChange" [])), (3, .ext (.modifier modOps)),
             (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
             (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
            hp0 jh0) with
      | none => simp [hr] at hMap
      | some q =>
        rcases q with ⟨rv, endSt⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨rfl, hj, hh⟩
        exact ⟨endSt, rfl, hj, hh⟩

private theorem umTcrArgsToSlots_ls (label : String) (checked enabled : Bool) (modOps : List UmTcrModOp) :
    umTcrArgsToSlots 0
      [.str label, .i32 (if checked then 1 else 0),
       .ext (.lambdaVal "onCheckedChange" []), .ext (.modifier modOps),
       .i32 (if enabled then 1 else 0), .ext .interactionSource,
       .ext .composer, .i32 0, .i32 0] =
    [(0, .str label), (1, .i32 (if checked then 1 else 0)),
     (2, .ext (.lambdaVal "onCheckedChange" [])), (3, .ext (.modifier modOps)),
     (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
     (6, .ext .composer), (7, .i32 0), (8, .i32 0)] := rfl

private theorem umTcr_runLabeledSwitch_eval
    (hp0 : UmTcrHeap) (objs : Array (Jvm.HeapObj UmTcrExt)) (label : String) (checked enabled : Bool)
    (callArgs : List UmTcrVal := [.ext .composer, .i32 0]) :
    let jh0 : Jvm.JvmHeap UmTcrExt := { objects := objs, statics := [] }
    umTcrRunLeafComposable (.runLabeledSwitch label checked enabled) callArgs jh0 hp0 =
      some (jh0, { hp0 with theme := hp0.theme.recordText label none none hp0.currentEnabled 14 false }) := by
  intro jh0
  rcases umTcr_labeledSwitch_runJvmResFast hp0 objs label checked enabled [] with ⟨endSt, hRun, hj, hh⟩
  rw [umTcrRunLeafComposable_runLabeledSwitch]
  have hRun' :
      Jvm.runJvmResFast umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog 0
        LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          (umTcrArgsToSlots 0
            [.str label, .i32 (if checked then 1 else 0),
             .ext (.lambdaVal "onCheckedChange" []), .ext (.modifier []),
             .i32 (if enabled then 1 else 0), .ext .interactionSource,
             .ext .composer, .i32 0, .i32 0])
          hp0 jh0) = some (.unit, endSt) := by
    rw [umTcrArgsToSlots_ls]
    exact hRun
  rw [umTcrEvalVoid_eq_of_runJvmResFast hRun']
  exact congrArg some (Prod.ext hj (by simpa [umTcrApplyModOps, umTcrExitModOps] using hh))

private theorem umTcrLayer1Disp_run : umTcrLayer1Disp.runComposableFn = umTcrRunLeafComposable := rfl

private theorem umTcrLayer2Disp_run : umTcrLayer2Disp.runComposableFn = umTcrRunLayer2Composable := rfl

private theorem umTcrLayer3Disp_run : umTcrLayer3Disp.runComposableFn = umTcrRunLayer3Composable := rfl

private theorem umTcrEmptyJvmHeap_eq :
    ({} : Jvm.JvmHeap UmTcrExt) = { objects := #[], statics := [] } := rfl

private theorem umTcr_runLabeledSwitch_eval_empty
    (hp0 : UmTcrHeap) (label : String) (checked enabled : Bool)
    (callArgs : List UmTcrVal := [.ext .composer, .i32 0]) :
    umTcrRunLeafComposable (.runLabeledSwitch label checked enabled) callArgs {} hp0 =
      some ({}, { hp0 with theme := hp0.theme.recordText label none none hp0.currentEnabled 14 false }) := by
  rw [umTcrEmptyJvmHeap_eq]
  exact umTcr_runLabeledSwitch_eval hp0 #[] label checked enabled callArgs

private theorem umTcr_runLayer2_movableList (stFn compV chV : UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    umTcrRunLayer2Composable (.composableLambda umTcrMovableListTarget [stFn]) [compV, chV] jh hp =
      umTcrEvalVoid umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
        [stFn, compV, chV] jh hp := by
  have hSz : umTcrMovableListTarget.utf8ByteSize = 205 := by jvm_rfl
  have hB : (umTcrMovableListTarget.toUTF8.get! 118 == 51) = true := by jvm_rfl
  unfold umTcrRunLayer2Composable umTcrRunLeafComposable
  dsimp only
  simp only [hSz, hB, ↓reduceIte]

private theorem umTcr_runLayer2_movableDetail (stFn compV chV : UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    umTcrRunLayer2Composable (.composableLambda umTcrMovableDetailTarget [stFn]) [compV, chV] jh hp =
      umTcrEvalVoid umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog
        [stFn, compV, chV] jh hp := by
  have hSz : umTcrMovableDetailTarget.utf8ByteSize = 205 := by jvm_rfl
  have hB : (umTcrMovableDetailTarget.toUTF8.get! 118 == 51) = false := by jvm_rfl
  unfold umTcrRunLayer2Composable umTcrRunLeafComposable
  dsimp only
  simp only [hSz, hB, Bool.false_eq_true, ↓reduceIte]

private def umTcrLam620Target : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt.ListDetailPaneScaffold$lambda$6$2$0:(Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def umTcrLam621Target : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt.ListDetailPaneScaffold$lambda$6$2$1:(Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private theorem umTcr_runLayer3_lam620 (fnV compV chV : UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    umTcrRunLayer3Composable (.composableLambda umTcrLam620Target [fnV]) [compV, chV] jh hp =
      umTcrEvalVoid umTcrLayer2Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog
        [fnV, compV, chV] jh hp := by
  have hSz : umTcrLam620Target.utf8ByteSize = 207 := by jvm_rfl
  have hB : (umTcrLam620Target.toUTF8.get! 122 == 48) = true := by jvm_rfl
  unfold umTcrRunLayer3Composable umTcrRunLayer2Composable umTcrRunLeafComposable
  dsimp only
  simp only [hSz, hB, ↓reduceIte]

private theorem umTcr_runLayer3_lam621 (fnV compV chV : UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    umTcrRunLayer3Composable (.composableLambda umTcrLam621Target [fnV]) [compV, chV] jh hp =
      umTcrEvalVoid umTcrLayer2Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog
        [fnV, compV, chV] jh hp := by
  have hSz : umTcrLam621Target.utf8ByteSize = 207 := by jvm_rfl
  have hB : (umTcrLam621Target.toUTF8.get! 122 == 48) = false := by jvm_rfl
  unfold umTcrRunLayer3Composable umTcrRunLayer2Composable umTcrRunLeafComposable
  dsimp only
  simp only [hSz, hB, Bool.false_eq_true, ↓reduceIte]

private theorem umTcr_ld_lam30_drop29 :
    ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog.drop 29 =
      .invokeinterface "kotlin/jvm/functions/Function2" "invoke"
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" ::
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog.drop 30 := rfl

private theorem umTcr_ld_lam40_drop29 :
    ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog.drop 29 =
      .invokeinterface "kotlin/jvm/functions/Function2" "invoke"
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" ::
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog.drop 30 := rfl

private theorem umTcr_ld_lam620_drop28 :
    ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog.drop 28 =
      .invokeinterface "kotlin/jvm/functions/Function2" "invoke"
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" ::
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog.drop 29 := rfl

private theorem umTcr_ld_lam621_drop28 :
    ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog.drop 28 =
      .invokeinterface "kotlin/jvm/functions/Function2" "invoke"
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" ::
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog.drop 29 := rfl

private theorem umTcr_ld_lam62_drop66 :
    ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog.drop 66 =
      .invokestatic "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" umTcrSurfaceDesc ::
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog.drop 67 := rfl

private theorem umTcr_ld_lam62_drop94 :
    ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog.drop 94 =
      .invokestatic "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" umTcrSurfaceDesc ::
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog.drop 95 := rfl

private theorem umTcr_ld_lam30_phase1_0 (hp0 : UmTcrHeap) (fn : UmTcrExt) :
    (Jvm.stepFastN umTcrLayer1Hooks 23 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 [.ext (.stateFn fn), .ext .composer, .i32 0]) hp0 {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap)) =
    some (57, 29, ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog.drop 29, 29,
      [.boxedInt 0, .ext .composer, .ext fn], {}, hp0) := by
  jvm_rfl

private theorem umTcr_ld_lam30_phase1_6 (hp0 : UmTcrHeap) (fn : UmTcrExt) :
    (Jvm.stepFastN umTcrLayer1Hooks 22 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 [.ext (.stateFn fn), .ext .composer, .i32 6]) hp0 {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap)) =
    some (58, 29, ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog.drop 29, 29,
      [.boxedInt 0, .ext .composer, .ext fn], {}, hp0) := by
  jvm_rfl

private theorem umTcr_ld_lam30_phase2_56 (locs : Nat → UmTcrVal) (hp1 : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrLayer1Hooks 56 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog 30
        (ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog.drop 30)
        ⟨30, [.ext .unitObj], locs, {}, hp1⟩).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
      some (.ext .unitObj, {}, hp1) := by
  jvm_rfl

private theorem umTcr_ld_lam30_phase2_57 (locs : Nat → UmTcrVal) (hp1 : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrLayer1Hooks 57 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog 30
        (ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog.drop 30)
        ⟨30, [.ext .unitObj], locs, {}, hp1⟩).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
      some (.ext .unitObj, {}, hp1) := by
  jvm_rfl

private theorem umTcr_ld_lam30_runJvmResFast_0 (hp0 : UmTcrHeap)
    (label : String) (checked enabled : Bool) :
    let hp1 := { hp0 with theme := hp0.theme.recordText label none none hp0.currentEnabled 14 false }
    ∃ endSt,
      Jvm.runJvmResFast umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
        (umTcrInitState
          (umTcrArgsToSlots 0 [.ext (.stateFn (.runLabeledSwitch label checked enabled)), .ext .composer, .i32 0])
          hp0 {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap = {} ∧
      endSt.heap = hp1 := by
  intro hp1
  have h1 := umTcr_ld_lam30_phase1_0 hp0 (.runLabeledSwitch label checked enabled)
  cases hs : Jvm.stepFastN umTcrLayer1Hooks 23 80
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog 0
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
      (umTcrInitState
        (umTcrArgsToSlots 0 [.ext (.stateFn (.runLabeledSwitch label checked enabled)), .ext .composer, .i32 0])
        hp0 {}) with
  | none => simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp⟩
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrLayer1Hooks 23 80
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog _ _ _ _ _ hs
      have hStep := Jvm.runJvmResFast_invokeinterface_step umTcrLayer1Hooks (f := 56)
        (prog := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog) (pc := 29) (pc0 := 29)
        (rest := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog.drop 30)
        (umTcr_stepInvokeInterface_fn2 umTcrLayer1Disp 29 0 (.runLabeledSwitch label checked enabled)
          [] mlocs {} {} hp0 hp1
          (by rw [umTcrLayer1Disp_run]; exact umTcr_runLabeledSwitch_eval_empty hp0 label checked enabled))
      have hMap :
          (Jvm.runJvmResFast umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog 0
              ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
              (umTcrInitState
                (umTcrArgsToSlots 0 [.ext (.stateFn (.runLabeledSwitch label checked enabled)), .ext .composer, .i32 0])
                hp0 {})).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
            some (.ext .unitObj, {}, hp1) := by
        rw [hFast, hJh, hHp, umTcr_ld_lam30_drop29, hStep]
        exact umTcr_ld_lam30_phase2_56 mlocs hp1
      cases hr : Jvm.runJvmResFast umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog 0
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
          (umTcrInitState
            (umTcrArgsToSlots 0 [.ext (.stateFn (.runLabeledSwitch label checked enabled)), .ext .composer, .i32 0])
            hp0 {}) with
      | none => simp [hr] at hMap
      | some q =>
        rcases q with ⟨rv, endSt⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨rfl, hj, hh⟩
        exact ⟨endSt, rfl, hj, hh⟩

private theorem umTcr_ld_lam30_runJvmResFast_6 (hp0 : UmTcrHeap)
    (label : String) (checked enabled : Bool) :
    let hp1 := { hp0 with theme := hp0.theme.recordText label none none hp0.currentEnabled 14 false }
    ∃ endSt,
      Jvm.runJvmResFast umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
        (umTcrInitState
          (umTcrArgsToSlots 0 [.ext (.stateFn (.runLabeledSwitch label checked enabled)), .ext .composer, .i32 6])
          hp0 {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap = {} ∧
      endSt.heap = hp1 := by
  intro hp1
  have h1 := umTcr_ld_lam30_phase1_6 hp0 (.runLabeledSwitch label checked enabled)
  cases hs : Jvm.stepFastN umTcrLayer1Hooks 22 80
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog 0
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
      (umTcrInitState
        (umTcrArgsToSlots 0 [.ext (.stateFn (.runLabeledSwitch label checked enabled)), .ext .composer, .i32 6])
        hp0 {}) with
  | none => simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp⟩
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrLayer1Hooks 22 80
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog _ _ _ _ _ hs
      have hStep := Jvm.runJvmResFast_invokeinterface_step umTcrLayer1Hooks (f := 57)
        (prog := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog) (pc := 29) (pc0 := 29)
        (rest := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog.drop 30)
        (umTcr_stepInvokeInterface_fn2 umTcrLayer1Disp 29 0 (.runLabeledSwitch label checked enabled)
          [] mlocs {} {} hp0 hp1
          (by rw [umTcrLayer1Disp_run]; exact umTcr_runLabeledSwitch_eval_empty hp0 label checked enabled))
      have hMap :
          (Jvm.runJvmResFast umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog 0
              ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
              (umTcrInitState
                (umTcrArgsToSlots 0 [.ext (.stateFn (.runLabeledSwitch label checked enabled)), .ext .composer, .i32 6])
                hp0 {})).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
            some (.ext .unitObj, {}, hp1) := by
        rw [hFast, hJh, hHp, umTcr_ld_lam30_drop29, hStep]
        exact umTcr_ld_lam30_phase2_57 mlocs hp1
      cases hr : Jvm.runJvmResFast umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog 0
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
          (umTcrInitState
            (umTcrArgsToSlots 0 [.ext (.stateFn (.runLabeledSwitch label checked enabled)), .ext .composer, .i32 6])
            hp0 {}) with
      | none => simp [hr] at hMap
      | some q =>
        rcases q with ⟨rv, endSt⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨rfl, hj, hh⟩
        exact ⟨endSt, rfl, hj, hh⟩

private theorem umTcr_ld_lam40_phase1 (hp0 : UmTcrHeap) (fn : UmTcrExt) :
    (Jvm.stepFastN umTcrLayer1Hooks 22 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 [.ext (.stateFn fn), .ext .composer, .i32 6]) hp0 {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap)) =
    some (58, 29, ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog.drop 29, 29,
      [.boxedInt 0, .ext .composer, .ext fn], {}, hp0) := by
  jvm_rfl

private theorem umTcr_ld_lam40_phase2 (locs : Nat → UmTcrVal) (hp1 : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrLayer1Hooks 57 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog 30
        (ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog.drop 30)
        ⟨30, [.ext .unitObj], locs, {}, hp1⟩).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
      some (.ext .unitObj, {}, hp1) := by
  jvm_rfl

private theorem umTcr_ld_lam40_runJvmResFast (hp0 : UmTcrHeap)
    (label : String) (checked enabled : Bool) :
    let hp1 := { hp0 with theme := hp0.theme.recordText label none none hp0.currentEnabled 14 false }
    ∃ endSt,
      Jvm.runJvmResFast umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog
        (umTcrInitState
          (umTcrArgsToSlots 0 [.ext (.stateFn (.runLabeledSwitch label checked enabled)), .ext .composer, .i32 6])
          hp0 {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap = {} ∧
      endSt.heap = hp1 := by
  intro hp1
  have h1 := umTcr_ld_lam40_phase1 hp0 (.runLabeledSwitch label checked enabled)
  cases hs : Jvm.stepFastN umTcrLayer1Hooks 22 80
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog 0
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog
      (umTcrInitState
        (umTcrArgsToSlots 0 [.ext (.stateFn (.runLabeledSwitch label checked enabled)), .ext .composer, .i32 6])
        hp0 {}) with
  | none => simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp⟩
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrLayer1Hooks 22 80
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog _ _ _ _ _ hs
      have hStep := Jvm.runJvmResFast_invokeinterface_step umTcrLayer1Hooks (f := 57)
        (prog := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog) (pc := 29) (pc0 := 29)
        (rest := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog.drop 30)
        (umTcr_stepInvokeInterface_fn2 umTcrLayer1Disp 29 0 (.runLabeledSwitch label checked enabled)
          [] mlocs {} {} hp0 hp1
          (by rw [umTcrLayer1Disp_run]; exact umTcr_runLabeledSwitch_eval_empty hp0 label checked enabled))
      have hMap :
          (Jvm.runJvmResFast umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog 0
              ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog
              (umTcrInitState
                (umTcrArgsToSlots 0 [.ext (.stateFn (.runLabeledSwitch label checked enabled)), .ext .composer, .i32 6])
                hp0 {})).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
            some (.ext .unitObj, {}, hp1) := by
        rw [hFast, hJh, hHp, umTcr_ld_lam40_drop29, hStep]
        exact umTcr_ld_lam40_phase2 mlocs hp1
      cases hr : Jvm.runJvmResFast umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog 0
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog
          (umTcrInitState
            (umTcrArgsToSlots 0 [.ext (.stateFn (.runLabeledSwitch label checked enabled)), .ext .composer, .i32 6])
            hp0 {}) with
      | none => simp [hr] at hMap
      | some q =>
        rcases q with ⟨rv, endSt⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨rfl, hj, hh⟩
        exact ⟨endSt, rfl, hj, hh⟩

private theorem umTcr_ld_lam620_phase1 (hp0 : UmTcrHeap) (fn : UmTcrExt) :
    (Jvm.stepFastN umTcrLayer2Hooks 22 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 [.ext fn, .ext .composer, .i32 0]) hp0 {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap)) =
    some (58, 28, ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog.drop 28, 28,
      [.boxedInt 6, .ext .composer, .ext fn], {}, hp0) := by
  jvm_rfl

private theorem umTcr_ld_lam620_phase2 (locs : Nat → UmTcrVal) (hp1 : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrLayer2Hooks 57 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog 29
        (ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog.drop 29)
        ⟨29, [.ext .unitObj], locs, {}, hp1⟩).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
      some (.ext .unitObj, {}, hp1) := by
  jvm_rfl

private theorem umTcr_ld_lam621_phase1 (hp0 : UmTcrHeap) (fn : UmTcrExt) :
    (Jvm.stepFastN umTcrLayer2Hooks 22 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog
        (umTcrInitState (umTcrArgsToSlots 0 [.ext fn, .ext .composer, .i32 0]) hp0 {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap)) =
    some (58, 28, ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog.drop 28, 28,
      [.boxedInt 6, .ext .composer, .ext fn], {}, hp0) := by
  jvm_rfl

private theorem umTcr_ld_lam621_phase2 (locs : Nat → UmTcrVal) (hp1 : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrLayer2Hooks 57 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog 29
        (ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog.drop 29)
        ⟨29, [.ext .unitObj], locs, {}, hp1⟩).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
      some (.ext .unitObj, {}, hp1) := by
  jvm_rfl

private theorem umTcr_ld_lam62_phase1_false (tr6 : SoundThemeTrack)
    (listLabel detailLabel : String) :
    let detailFn : UmTcrExt :=
      .composableLambda umTcrMovableDetailTarget [.ext (.stateFn (.runLabeledSwitch detailLabel false true))]
    let lam621 : UmTcrExt := .composableLambda umTcrLam621Target [.ext detailFn]
    (Jvm.stepFastN umTcrLayer3Hooks 59 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs62 false listLabel detailLabel)) { theme := tr6 })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 p.2.2.2.locals 3)) =
    some (101, 94, ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog.drop 94, 94,
      [.i32 127, .i32 12582912, .ext .composer, .ext lam621,
       .null, .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0), .i64 0, .i64 0, .null, .null],
      {}, { theme := tr6 }, .ext .composer) := by
  intro detailFn lam621; jvm_rfl

private theorem umTcr_ld_lam62_phase1_true (tr6 : SoundThemeTrack)
    (listLabel detailLabel : String) :
    let listFn : UmTcrExt :=
      .composableLambda umTcrMovableListTarget [.ext (.stateFn (.runLabeledSwitch listLabel true true))]
    let lam620 : UmTcrExt := .composableLambda umTcrLam620Target [.ext listFn]
    (Jvm.stepFastN umTcrLayer3Hooks 59 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs62 true listLabel detailLabel)) { theme := tr6 })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 p.2.2.2.locals 3)) =
    some (101, 66, ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog.drop 66, 66,
      [.i32 127, .i32 12582912, .ext .composer, .ext lam620,
       .null, .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0), .i64 0, .i64 0, .null, .null],
      {}, { theme := tr6 }, .ext .composer) := by
  intro listFn lam620; jvm_rfl

private theorem umTcr_ld_lam62_phase2_false (rest : Nat → UmTcrVal) (hpEnd : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrLayer3Hooks 100 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog 95
        (ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog.drop 95)
        ⟨95, [], umTcrOverrideLocals [(3, .ext .composer)] rest, {}, hpEnd⟩).map
      (fun p => (p.1, p.2.heap)) =
      some (.ext .unitObj, hpEnd) := by
  jvm_rfl

private theorem umTcr_ld_lam62_phase2_true (rest : Nat → UmTcrVal) (hpEnd : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrLayer3Hooks 100 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog 67
        (ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog.drop 67)
        ⟨67, [], umTcrOverrideLocals [(3, .ext .composer)] rest, {}, hpEnd⟩).map
      (fun p => (p.1, p.2.heap)) =
      some (.ext .unitObj, hpEnd) := by
  jvm_rfl

private theorem umTcr_ld_lam621_eval (hp0 : UmTcrHeap) (detailLabel : String) :
    let detailFn : UmTcrExt :=
      .composableLambda umTcrMovableDetailTarget [.ext (.stateFn (.runLabeledSwitch detailLabel false true))]
    let hp1 := { hp0 with theme := hp0.theme.recordText detailLabel none none hp0.currentEnabled 14 false }
    umTcrLayer3Disp.runComposableFn (.composableLambda umTcrLam621Target [.ext detailFn])
      [.ext .composer, .i32 0] {} hp0 = some ({}, hp1) := by
  intro detailFn hp1
  rw [umTcrLayer3Disp_run]
  have hDetailFn :
      umTcrLayer2Disp.runComposableFn detailFn [.ext .composer, .i32 6] {} hp0 = some ({}, hp1) := by
    rw [umTcrLayer2Disp_run]
    rcases umTcr_ld_lam40_runJvmResFast hp0 detailLabel false true with ⟨endSt, hRun, hj, hh⟩
    rw [umTcr_runLayer2_movableDetail, umTcrEvalVoid_eq_of_runJvmResFast hRun]
    exact congrArg some (Prod.ext hj hh)
  have h1 := umTcr_ld_lam621_phase1 hp0 detailFn
  cases hs1 : Jvm.stepFastN umTcrLayer2Hooks 22 80
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog 0
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog
      (umTcrInitState (umTcrArgsToSlots 0 [.ext detailFn, .ext .composer, .i32 0]) hp0 {}) with
  | none => simp [hs1] at h1
  | some q1 =>
    rcases q1 with ⟨r1, np1, mi1, sm1⟩
    cases sm1 with
    | mk pc1 stk1 locs1 jh1 h1' =>
      simp only [hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hj1, hh1⟩
      have hf1 := Jvm.runJvmResFast_of_stepFastN umTcrLayer2Hooks 22 80
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog _ _ _ _ _ hs1
      have hst1 := Jvm.runJvmResFast_invokeinterface_step umTcrLayer2Hooks (f := 57)
        (prog := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog) (pc := 28) (pc0 := 28)
        (rest := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog.drop 29)
        (umTcr_stepInvokeInterface_fn2 umTcrLayer2Disp 28 6 detailFn [] locs1 {} {} hp0 hp1 hDetailFn)
      have hm1 :
          (Jvm.runJvmResFast umTcrLayer2Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog 0
              ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog
              (umTcrInitState (umTcrArgsToSlots 0 [.ext detailFn, .ext .composer, .i32 0]) hp0 {})).map
            (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
            some (.ext .unitObj, {}, hp1) := by
        rw [hf1, hj1, hh1, umTcr_ld_lam621_drop28, hst1]
        exact umTcr_ld_lam621_phase2 locs1 hp1
      rw [umTcr_runLayer3_lam621]
      exact umTcrEvalVoid_of_map hm1

private theorem umTcr_ld_lam620_eval (hp0 : UmTcrHeap) (listLabel : String) :
    let listFn : UmTcrExt :=
      .composableLambda umTcrMovableListTarget [.ext (.stateFn (.runLabeledSwitch listLabel true true))]
    let hp1 := { hp0 with theme := hp0.theme.recordText listLabel none none hp0.currentEnabled 14 false }
    umTcrLayer3Disp.runComposableFn (.composableLambda umTcrLam620Target [.ext listFn])
      [.ext .composer, .i32 0] {} hp0 = some ({}, hp1) := by
  intro listFn hp1
  rw [umTcrLayer3Disp_run]
  have hListFn :
      umTcrLayer2Disp.runComposableFn listFn [.ext .composer, .i32 6] {} hp0 = some ({}, hp1) := by
    rw [umTcrLayer2Disp_run]
    rcases umTcr_ld_lam30_runJvmResFast_6 hp0 listLabel true true with ⟨endSt, hRun, hj, hh⟩
    rw [umTcr_runLayer2_movableList, umTcrEvalVoid_eq_of_runJvmResFast hRun]
    exact congrArg some (Prod.ext hj hh)
  have h1 := umTcr_ld_lam620_phase1 hp0 listFn
  cases hs1 : Jvm.stepFastN umTcrLayer2Hooks 22 80
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog 0
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog
      (umTcrInitState (umTcrArgsToSlots 0 [.ext listFn, .ext .composer, .i32 0]) hp0 {}) with
  | none => simp [hs1] at h1
  | some q1 =>
    rcases q1 with ⟨r1, np1, mi1, sm1⟩
    cases sm1 with
    | mk pc1 stk1 locs1 jh1 h1' =>
      simp only [hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hj1, hh1⟩
      have hf1 := Jvm.runJvmResFast_of_stepFastN umTcrLayer2Hooks 22 80
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog _ _ _ _ _ hs1
      have hst1 := Jvm.runJvmResFast_invokeinterface_step umTcrLayer2Hooks (f := 57)
        (prog := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog) (pc := 28) (pc0 := 28)
        (rest := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog.drop 29)
        (umTcr_stepInvokeInterface_fn2 umTcrLayer2Disp 28 6 listFn [] locs1 {} {} hp0 hp1 hListFn)
      have hm1 :
          (Jvm.runJvmResFast umTcrLayer2Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog 0
              ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog
              (umTcrInitState (umTcrArgsToSlots 0 [.ext listFn, .ext .composer, .i32 0]) hp0 {})).map
            (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
            some (.ext .unitObj, {}, hp1) := by
        rw [hf1, hj1, hh1, umTcr_ld_lam620_drop28, hst1]
        exact umTcr_ld_lam620_phase2 locs1 hp1
      rw [umTcr_runLayer3_lam620]
      exact umTcrEvalVoid_of_map hm1

private theorem umTcr_ld_1pane_stage3_false
    (tr6 : SoundThemeTrack) (listLabel detailLabel : String) :
    ∃ stInner,
      Jvm.runJvmRes umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs62 false listLabel detailLabel))
          { theme := tr6 }) =
        some (.ext .unitObj, stInner) ∧
      stInner.heap.theme.emittedTexts =
        ((tr6.enterOpaqueSurface .surface none).recordText detailLabel none none true 14 false).emittedTexts := by
  have h1 := umTcr_ld_lam62_phase1_false tr6 listLabel detailLabel
  cases hs : Jvm.stepFastN umTcrLayer3Hooks 59 160
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog 0
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
      (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs62 false listLabel detailLabel))
        { theme := tr6 }) with
  | none => simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp, hLoc3⟩
      have hLocEq : mlocs = umTcrOverrideLocals [(3, .ext .composer)] mlocs :=
        umTcr_eq_overrideLocals [(3, .ext .composer)] mlocs (by simp [hLoc3])
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrLayer3Hooks 59 160
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog _ _ _ _ _ hs
      let trSurf := { tr6.enterOpaqueSurface .surface none with scheme := tr6.scheme }
      let hpSurf : UmTcrHeap := { theme := trSurf }
      let hpAfter : UmTcrHeap := { hpSurf with theme := trSurf.recordText detailLabel none none true 14 false }
      let hpExit : UmTcrHeap := { hpAfter with theme := { hpAfter.theme.exitFrame with scheme := tr6.scheme } }
      let detailFn : UmTcrExt :=
        .composableLambda umTcrMovableDetailTarget [.ext (.stateFn (.runLabeledSwitch detailLabel false true))]
      let lam621 : UmTcrExt := .composableLambda umTcrLam621Target [.ext detailFn]
      have hStep94 := Jvm.runJvmResFast_invokestatic_step umTcrLayer3Hooks (f := 100)
        (prog := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog) (pc := 94) (pc0 := 94)
        (rest := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog.drop 95)
        (umTcr_stepInvokeStatic_surface_default127 umTcrLayer3Disp 94 12582912 lam621
          .null (.f32 (Float32.ofBits 0)) .null (Float32.ofBits 0) 0 0 [] mlocs {} {}
          { theme := tr6 } hpAfter rfl (umTcr_ld_lam621_eval hpSurf detailLabel))
      have hMap :
          (Jvm.runJvmResFast umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog 0
              ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
              (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs62 false listLabel detailLabel))
                { theme := tr6 })).map (fun p => (p.1, p.2.heap)) =
            some (.ext .unitObj, hpExit) := by
        rw [hFast, hJh, hHp, umTcr_ld_lam62_drop94, hStep94]
        have hStEq : (⟨95, [], mlocs, {}, hpExit⟩ : UmTcrState) =
            ⟨95, [], umTcrOverrideLocals [(3, .ext .composer)] mlocs, {}, hpExit⟩ :=
          congrArg (fun l => (⟨95, [], l, {}, hpExit⟩ : UmTcrState)) hLocEq
        rw [hStEq]
        exact umTcr_ld_lam62_phase2_false mlocs hpExit
      cases hr : Jvm.runJvmResFast umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog 0
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
          (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs62 false listLabel detailLabel))
            { theme := tr6 }) with
      | none => simp [hr] at hMap
      | some q =>
        rcases q with ⟨rv, stInner⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨rfl, hh⟩
        exact ⟨stInner, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr,
          by simp [hh, hpExit, hpAfter, trSurf, SoundThemeTrack.exitFrame, SoundThemeTrack.enterOpaqueSurface, SoundThemeTrack.recordText]⟩

private theorem umTcr_ld_1pane_stage3_true
    (tr6 : SoundThemeTrack) (listLabel detailLabel : String) :
    ∃ stInner,
      Jvm.runJvmRes umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs62 true listLabel detailLabel))
          { theme := tr6 }) =
        some (.ext .unitObj, stInner) ∧
      stInner.heap.theme.emittedTexts =
        ((tr6.enterOpaqueSurface .surface none).recordText listLabel none none true 14 false).emittedTexts := by
  have h1 := umTcr_ld_lam62_phase1_true tr6 listLabel detailLabel
  cases hs : Jvm.stepFastN umTcrLayer3Hooks 59 160
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog 0
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
      (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs62 true listLabel detailLabel))
        { theme := tr6 }) with
  | none => simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp, hLoc3⟩
      have hLocEq : mlocs = umTcrOverrideLocals [(3, .ext .composer)] mlocs :=
        umTcr_eq_overrideLocals [(3, .ext .composer)] mlocs (by simp [hLoc3])
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrLayer3Hooks 59 160
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog _ _ _ _ _ hs
      let trSurf := { tr6.enterOpaqueSurface .surface none with scheme := tr6.scheme }
      let hpSurf : UmTcrHeap := { theme := trSurf }
      let hpAfter : UmTcrHeap := { hpSurf with theme := trSurf.recordText listLabel none none true 14 false }
      let hpExit : UmTcrHeap := { hpAfter with theme := { hpAfter.theme.exitFrame with scheme := tr6.scheme } }
      let listFn : UmTcrExt :=
        .composableLambda umTcrMovableListTarget [.ext (.stateFn (.runLabeledSwitch listLabel true true))]
      let lam620 : UmTcrExt := .composableLambda umTcrLam620Target [.ext listFn]
      have hStep66 := Jvm.runJvmResFast_invokestatic_step umTcrLayer3Hooks (f := 100)
        (prog := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog) (pc := 66) (pc0 := 66)
        (rest := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog.drop 67)
        (umTcr_stepInvokeStatic_surface_default127 umTcrLayer3Disp 66 12582912 lam620
          .null (.f32 (Float32.ofBits 0)) .null (Float32.ofBits 0) 0 0 [] mlocs {} {}
          { theme := tr6 } hpAfter rfl (umTcr_ld_lam620_eval hpSurf listLabel))
      have hMap :
          (Jvm.runJvmResFast umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog 0
              ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
              (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs62 true listLabel detailLabel))
                { theme := tr6 })).map (fun p => (p.1, p.2.heap)) =
            some (.ext .unitObj, hpExit) := by
        rw [hFast, hJh, hHp, umTcr_ld_lam62_drop66, hStep66]
        have hStEq : (⟨67, [], mlocs, {}, hpExit⟩ : UmTcrState) =
            ⟨67, [], umTcrOverrideLocals [(3, .ext .composer)] mlocs, {}, hpExit⟩ :=
          congrArg (fun l => (⟨67, [], l, {}, hpExit⟩ : UmTcrState)) hLocEq
        rw [hStEq]
        exact umTcr_ld_lam62_phase2_true mlocs hpExit
      cases hr : Jvm.runJvmResFast umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog 0
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
          (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs62 true listLabel detailLabel))
            { theme := tr6 }) with
      | none => simp [hr] at hMap
      | some q =>
        rcases q with ⟨rv, stInner⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨rfl, hh⟩
        exact ⟨stInner, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr,
          by simp [hh, hpExit, hpAfter, trSurf, SoundThemeTrack.exitFrame, SoundThemeTrack.enterOpaqueSurface, SoundThemeTrack.recordText]⟩

private theorem umTcr_ld_1pane_stage3_eval
    (tr6 : SoundThemeTrack) (showList : Bool) (listLabel detailLabel : String) :
    let lbl := if showList then listLabel else detailLabel
    ∃ stInner,
      Jvm.runJvmRes umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs62 showList listLabel detailLabel))
          { theme := tr6 }) =
        some (.ext .unitObj, stInner) ∧
      stInner.heap.theme.emittedTexts =
        ((tr6.enterOpaqueSurface .surface none).recordText lbl none none true 14 false).emittedTexts := by
  cases showList
  · exact umTcr_ld_1pane_stage3_false tr6 listLabel detailLabel
  · exact umTcr_ld_1pane_stage3_true tr6 listLabel detailLabel

private theorem umTcr_ld_1pane_lam6_drop1462 :
    ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog.drop 1462 =
      .invokestatic "com/alexvanyo/composelife/ui/util/AnimatedContentKt" "AnimatedContent" umTcrAnimatedContentDesc ::
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog.drop 1463 := rfl

private def umTcrLam62Target : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt.ListDetailPaneScaffold$lambda$6$2:(Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private theorem umTcr_runLayer2_lam62 (listFn detailFn : UmTcrVal) (showList : Bool)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    umTcrRunLayer2Composable (.composableLambda umTcrLam62Target [listFn, detailFn])
      [.i32 (if showList then 1 else 0), .ext .composer, .i32 0] jh hp =
      some (jh, { hp with deferredCalls := hp.deferredCalls ++
        [(238, [listFn, detailFn, .i32 (if showList then 1 else 0), .ext .composer, .i32 0], hp.theme)] }) := by
  have hSz : umTcrLam62Target.utf8ByteSize = 238 := by jvm_rfl
  unfold umTcrRunLayer2Composable umTcrRunLeafComposable umTcrRecordDeferred
  dsimp only
  simp only [hSz, List.cons_append, List.nil_append]

private theorem umTcr_ld_1pane_lam6_phase1
    (tr6 : SoundThemeTrack) (showList : Bool) (listLabel detailLabel : String) :
    let listFn : UmTcrVal := .ext (.composableLambda umTcrMovableListTarget
      [.ext (.stateFn (.runLabeledSwitch listLabel true true))])
    let detailFn : UmTcrVal := .ext (.composableLambda umTcrMovableDetailTarget
      [.ext (.stateFn (.runLabeledSwitch detailLabel false true))])
    let jh1 : Jvm.JvmHeap UmTcrExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/TargetState$Single"
          [("current", .boxedBool showList)]] }
    (Jvm.stepFastN umTcrLayer2Hooks 59 400 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs6 showList listLabel detailLabel)) { theme := tr6 })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 p.2.2.2.locals 7)) =
    some (341, 1462, ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog.drop 1462, 1462,
      [.i32 502, .i32 805309440, .ext .composer,
       .ext (.composableLambda umTcrLam62Target [listFn, detailFn]),
       .null, .null, .i32 0, .null, .null, .ext (.composableLambda "ListDetailPaneScaffold$transitionSpec" []),
       .null, .null, .heapRef 0],
      jh1, { theme := tr6 }, .ext .composer) := by
  intro listFn detailFn jh1
  cases showList <;> jvm_rfl

private theorem umTcr_ld_1pane_lam6_phase2 (rest : Nat → UmTcrVal)
    (objs : Array (Jvm.HeapObj UmTcrExt)) (hpEnd : UmTcrHeap) :
    let jhEnd : Jvm.JvmHeap UmTcrExt := { objects := objs, statics := [] }
    (Jvm.runJvmResFast umTcrLayer2Hooks 340 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog 1463
        (ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog.drop 1463)
        ⟨1463, [], umTcrOverrideLocals [(7, .ext .composer)] rest, jhEnd, hpEnd⟩).map
      (fun p => (p.1, p.2.heap.deferredCalls)) =
      some (.ext .unitObj, hpEnd.deferredCalls) := by
  intro jhEnd; jvm_rfl

private theorem umTcr_ld_1pane_stage2_eval
    (tr6 : SoundThemeTrack) (showList : Bool) (listLabel detailLabel : String) :
    ∃ stMid,
      Jvm.runJvmRes umTcrLayer2Hooks 400 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs6 showList listLabel detailLabel)) { theme := tr6 }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.deferredCalls = [(238, umTcrLd1PaneArgs62 showList listLabel detailLabel, tr6)] := by
  let listFn : UmTcrVal := .ext (.composableLambda umTcrMovableListTarget
    [.ext (.stateFn (.runLabeledSwitch listLabel true true))])
  let detailFn : UmTcrVal := .ext (.composableLambda umTcrMovableDetailTarget
    [.ext (.stateFn (.runLabeledSwitch detailLabel false true))])
  let objs1 : Array (Jvm.HeapObj UmTcrExt) :=
    #[.instance "com/alexvanyo/composelife/ui/util/TargetState$Single"
        [("current", .boxedBool showList)]]
  let jh1 : Jvm.JvmHeap UmTcrExt := { objects := objs1, statics := [] }
  let hpEnd : UmTcrHeap :=
    { theme := tr6, deferredCalls := [(238, umTcrLd1PaneArgs62 showList listLabel detailLabel, tr6)] }
  have h1 := umTcr_ld_1pane_lam6_phase1 tr6 showList listLabel detailLabel
  cases hs : Jvm.stepFastN umTcrLayer2Hooks 59 400
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog 0
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
      (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs6 showList listLabel detailLabel)) { theme := tr6 }) with
  | none => simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid0⟩
    cases stMid0 with
    | mk mpc mstk mlocs mjh mhp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp, hLoc7⟩
      have hLocEq : mlocs = umTcrOverrideLocals [(7, .ext .composer)] mlocs :=
        umTcr_eq_overrideLocals [(7, .ext .composer)] mlocs (by simp [hLoc7])
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrLayer2Hooks 59 400
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog _ _ _ _ _ hs
      have hRead : jh1.readField? (.heapRef 0) "current" = some (.boxedBool showList) := by
        cases showList <;> rfl
      have hContent :
          umTcrLayer2Disp.runComposableFn (.composableLambda umTcrLam62Target [listFn, detailFn])
            [.i32 (if showList then 1 else 0), .ext .composer, .i32 0] jh1 { theme := tr6 } =
          some (jh1, hpEnd) := by
        simpa [umTcrLayer2Disp, hpEnd, umTcrLd1PaneArgs62, listFn, detailFn] using
          umTcr_runLayer2_lam62 listFn detailFn showList jh1 { theme := tr6 }
      have hStep := Jvm.runJvmResFast_invokestatic_step umTcrLayer2Hooks (f := 340)
        (prog := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog) (pc := 1462) (pc0 := 1462)
        (rest := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog.drop 1463)
        (umTcr_stepInvokeStatic_animatedContent umTcrLayer2Disp 1462 0 showList
          .null (.ext (.composableLambda "ListDetailPaneScaffold$transitionSpec" [])) .null .null (.i32 0) .null .null
          (.i32 805309440) (.i32 502) (.composableLambda umTcrLam62Target [listFn, detailFn])
          [] mlocs jh1 jh1 { theme := tr6 } hpEnd rfl hRead hContent)
      have hMap :
          (Jvm.runJvmResFast umTcrLayer2Hooks 400 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog 0
              ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
              (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs6 showList listLabel detailLabel))
                { theme := tr6 })).map (fun p => (p.1, p.2.heap.deferredCalls)) =
            some (.ext .unitObj, [(238, umTcrLd1PaneArgs62 showList listLabel detailLabel, tr6)]) := by
        rw [hFast, hJh, hHp, umTcr_ld_1pane_lam6_drop1462, hStep]
        have hStEq : (⟨1463, [], mlocs, jh1, hpEnd⟩ : UmTcrState) =
            ⟨1463, [], umTcrOverrideLocals [(7, .ext .composer)] mlocs, jh1, hpEnd⟩ :=
          congrArg (fun l => (⟨1463, [], l, jh1, hpEnd⟩ : UmTcrState)) hLocEq
        rw [hStEq]
        exact umTcr_ld_1pane_lam6_phase2 mlocs objs1 hpEnd
      cases hr : Jvm.runJvmResFast umTcrLayer2Hooks 400
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog 0
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
          (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs6 showList listLabel detailLabel))
            { theme := tr6 }) with
      | none => simp [hr] at hMap
      | some q =>
        rcases q with ⟨rv, stMid⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨rfl, hd⟩
        exact ⟨stMid, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hd⟩

private theorem umTcr_composeLifeTheme_lam1_drop49 :
    ThemeKt_ComposeLifeTheme_lambda_1_prog.drop 49 =
      .invokespecial "androidx/compose/material3/Typography" "<init>" umTcrTypographyInitDesc ::
      ThemeKt_ComposeLifeTheme_lambda_1_prog.drop 50 := rfl

private theorem umTcr_composeLifeTheme_lam1_drop54 :
    ThemeKt_ComposeLifeTheme_lambda_1_prog.drop 54 =
      .invokestatic "androidx/compose/material3/MaterialThemeKt" "MaterialTheme" umTcrMaterialThemeDesc ::
      ThemeKt_ComposeLifeTheme_lambda_1_prog.drop 55 := rfl

private theorem umTcr_composeLifeTheme_1_drop126 :
    ThemeKt_ComposeLifeTheme_1_prog.drop 126 =
      .invokestatic "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider"
        "(Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" ::
      ThemeKt_ComposeLifeTheme_1_prog.drop 127 := rfl

private theorem umTcr_composeLifeTheme_lam1_phase1
    (darkTheme : Bool) (contentFn : UmTcrExt) (hp0 : UmTcrHeap) :
    (Jvm.stepFastN umTcrLayer2Hooks 43 160 ThemeKt_ComposeLifeTheme_lambda_1_prog 0
        ThemeKt_ComposeLifeTheme_lambda_1_prog
        (umTcrInitState
          (umTcrArgsToSlots 0 [.i32 (if darkTheme then 1 else 0), .ext contentFn, .ext .composer, .i32 0])
          hp0 {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 p.2.2.2.locals 1, p.2.2.2.locals 2)) =
    some (117, 49, ThemeKt_ComposeLifeTheme_lambda_1_prog.drop 49, 49,
      [.null, .i32 32767, .null, .null, .null, .null, .null, .null, .null, .null, .null,
       .null, .null, .null, .null, .null, .null, .heapRef 0,
       .heapRef 0, .null, .ext (.colorScheme (m3DefaultColorScheme darkTheme))],
      { objects := #[.instance "androidx/compose/material3/Typography" []] },
      hp0, .ext contentFn, .ext .composer) := by
  cases darkTheme <;> jvm_rfl

private theorem umTcr_composeLifeTheme_lam1_mid50to54
    (darkTheme : Bool) (contentFn : UmTcrExt) (rest : Nat → UmTcrVal) (hp0 : UmTcrHeap) :
    (Jvm.stepFastN umTcrLayer2Hooks 4 116 ThemeKt_ComposeLifeTheme_lambda_1_prog 50
        (ThemeKt_ComposeLifeTheme_lambda_1_prog.drop 50)
        ⟨50, [.heapRef 0, .null, .ext (.colorScheme (m3DefaultColorScheme darkTheme))],
         umTcrOverrideLocals [(1, .ext contentFn), (2, .ext .composer)] rest,
         { objects := #[.instance "androidx/compose/material3/Typography" []] }, hp0⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap)) =
    some (112, 54, ThemeKt_ComposeLifeTheme_lambda_1_prog.drop 54, 54,
      [.i32 2, .i32 384, .ext .composer, .ext contentFn, .heapRef 0, .null,
       .ext (.colorScheme (m3DefaultColorScheme darkTheme))],
      { objects := #[.instance "androidx/compose/material3/Typography" []] }, hp0) := by
  cases darkTheme <;> jvm_rfl

private theorem umTcr_composeLifeTheme_lam1_tail55
    (locs : Nat → UmTcrVal) (objs : Array (Jvm.HeapObj UmTcrExt)) (hpEnd : UmTcrHeap) :
    let jhEnd : Jvm.JvmHeap UmTcrExt := { objects := objs, statics := [] }
    (Jvm.runJvmResFast umTcrLayer2Hooks 111 ThemeKt_ComposeLifeTheme_lambda_1_prog 55
        (ThemeKt_ComposeLifeTheme_lambda_1_prog.drop 55)
        ⟨55, [], locs, jhEnd, hpEnd⟩).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
      some (.ext .unitObj, jhEnd, hpEnd) := by
  intro jhEnd; jvm_rfl

private theorem umTcr_composeLifeTheme_lam1_exec
    (darkTheme : Bool) (contentFn : UmTcrExt) (hp0 : UmTcrHeap)
    (objsEnd : Array (Jvm.HeapObj UmTcrExt)) (hpEnd : UmTcrHeap)
    (hContent :
      umTcrRunLayer2Composable contentFn [.ext .composer, .i32 0]
        { objects := #[.instance "androidx/compose/material3/Typography" []], statics := [] }
        { hp0 with theme := { hp0.theme with scheme := m3DefaultColorScheme darkTheme },
                   installedScheme := some (m3DefaultColorScheme darkTheme) } =
      some ({ objects := objsEnd, statics := [] }, hpEnd)) :
    umTcrEvalVoid umTcrLayer2Hooks 160 ThemeKt_ComposeLifeTheme_lambda_1_prog
      [.i32 (if darkTheme then 1 else 0), .ext contentFn, .ext .composer, .i32 0] {} hp0 =
      some ({ objects := objsEnd, statics := [] }, hpEnd) := by
  have h1 := umTcr_composeLifeTheme_lam1_phase1 darkTheme contentFn hp0
  cases hs : Jvm.stepFastN umTcrLayer2Hooks 43 160 ThemeKt_ComposeLifeTheme_lambda_1_prog 0
      ThemeKt_ComposeLifeTheme_lambda_1_prog
      (umTcrInitState
        (umTcrArgsToSlots 0 [.i32 (if darkTheme then 1 else 0), .ext contentFn, .ext .composer, .i32 0])
        hp0 {}) with
  | none => simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp, hLoc1, hLoc2⟩
      have hLocEq : mlocs = umTcrOverrideLocals [(1, .ext contentFn), (2, .ext .composer)] mlocs :=
        umTcr_eq_overrideLocals [(1, .ext contentFn), (2, .ext .composer)] mlocs
          (by simp [hLoc1, hLoc2])
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrLayer2Hooks 43 160
        ThemeKt_ComposeLifeTheme_lambda_1_prog 0 ThemeKt_ComposeLifeTheme_lambda_1_prog _ _ _ _ _ hs
      have hStep49 := Jvm.runJvmResFast_invokespecial_step umTcrLayer2Hooks (f := 116)
        (prog := ThemeKt_ComposeLifeTheme_lambda_1_prog) (pc := 49) (pc0 := 49)
        (rest := ThemeKt_ComposeLifeTheme_lambda_1_prog.drop 50)
        (umTcr_stepInvokeSpecial_typography umTcrLayer2Disp 49
          .null .null .null .null .null .null .null .null .null .null .null .null .null .null .null
          (.i32 32767) .null 0
          [.heapRef 0, .null, .ext (.colorScheme (m3DefaultColorScheme darkTheme))] mlocs
          { objects := #[.instance "androidx/compose/material3/Typography" []] } hp0 rfl)
      have hMid := umTcr_composeLifeTheme_lam1_mid50to54 darkTheme contentFn mlocs hp0
      cases hs2 : Jvm.stepFastN umTcrLayer2Hooks 4 116 ThemeKt_ComposeLifeTheme_lambda_1_prog 50
          (ThemeKt_ComposeLifeTheme_lambda_1_prog.drop 50)
          ⟨50, [.heapRef 0, .null, .ext (.colorScheme (m3DefaultColorScheme darkTheme))],
           umTcrOverrideLocals [(1, .ext contentFn), (2, .ext .composer)] mlocs,
           { objects := #[.instance "androidx/compose/material3/Typography" []] }, hp0⟩ with
      | none => simp [hs2] at hMid
      | some p2 =>
        rcases p2 with ⟨rem2, nextPc2, midInstrs2, stMid2⟩
        cases stMid2 with
        | mk mpc2 mstk2 mlocs2 mjh2 mhp2 =>
          simp only [hs2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMid
          rcases hMid with ⟨rfl, rfl, rfl, rfl, rfl, hJh2, hHp2⟩
          have hFast2 := Jvm.runJvmResFast_of_stepFastN umTcrLayer2Hooks 4 116
            ThemeKt_ComposeLifeTheme_lambda_1_prog 50 (ThemeKt_ComposeLifeTheme_lambda_1_prog.drop 50)
            _ _ _ _ _ hs2
          have hStep54 := Jvm.runJvmResFast_invokestatic_step umTcrLayer2Hooks (f := 111)
            (prog := ThemeKt_ComposeLifeTheme_lambda_1_prog) (pc := 54) (pc0 := 54)
            (rest := ThemeKt_ComposeLifeTheme_lambda_1_prog.drop 55)
            (umTcr_stepInvokeStatic_materialTheme umTcrLayer2Disp 54 2 384 contentFn (.heapRef 0) .null
              (m3DefaultColorScheme darkTheme) [] mlocs2
              { objects := #[.instance "androidx/compose/material3/Typography" []], statics := [] }
              { objects := objsEnd, statics := [] } hp0 hpEnd rfl rfl hContent)
          have hMap :
              (Jvm.runJvmResFast umTcrLayer2Hooks 160 ThemeKt_ComposeLifeTheme_lambda_1_prog 0
                  ThemeKt_ComposeLifeTheme_lambda_1_prog
                  (umTcrInitState
                    (umTcrArgsToSlots 0 [.i32 (if darkTheme then 1 else 0), .ext contentFn, .ext .composer, .i32 0])
                    hp0 {})).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
                some (.ext .unitObj, { objects := objsEnd, statics := [] }, hpEnd) := by
            rw [hFast, hJh, hHp, umTcr_composeLifeTheme_lam1_drop49, hStep49]
            have hStEq : (⟨50, [.heapRef 0, .null, .ext (.colorScheme (m3DefaultColorScheme darkTheme))],
                mlocs, { objects := #[.instance "androidx/compose/material3/Typography" []] }, hp0⟩ : UmTcrState) =
                ⟨50, [.heapRef 0, .null, .ext (.colorScheme (m3DefaultColorScheme darkTheme))],
                 umTcrOverrideLocals [(1, .ext contentFn), (2, .ext .composer)] mlocs,
                 { objects := #[.instance "androidx/compose/material3/Typography" []] }, hp0⟩ :=
              congrArg (fun l => (⟨50, [.heapRef 0, .null, .ext (.colorScheme (m3DefaultColorScheme darkTheme))],
                l, { objects := #[.instance "androidx/compose/material3/Typography" []] }, hp0⟩ : UmTcrState)) hLocEq
            rw [hStEq, hFast2, hJh2, hHp2, umTcr_composeLifeTheme_lam1_drop54, hStep54]
            exact umTcr_composeLifeTheme_lam1_tail55 mlocs2 objsEnd hpEnd
          exact umTcrEvalVoid_of_map hMap

private theorem umTcr_composeLifeTheme_1_phase1
    (darkTheme : Bool) (contentFn : UmTcrExt) :
    (Jvm.stepFastN umTcrLayer3Hooks 99 300 ThemeKt_ComposeLifeTheme_1_prog 0
        ThemeKt_ComposeLifeTheme_1_prog
        (umTcrInitState
          [(0, .i32 (if darkTheme then 1 else 0)),
           (1, .ext contentFn),
           (2, .ext .composer), (3, .i32 0)]
          { localThemeApplied := false })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 p.2.2.2.locals 0, p.2.2.2.locals 1, p.2.2.2.locals 2, p.2.2.2.locals 3)) =
    some (201, 126, ThemeKt_ComposeLifeTheme_1_prog.drop 126, 126,
      [.i32 48, .ext .composer,
       .ext (.composableLambda
         "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/ThemeKt.ComposeLifeTheme$lambda$1:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
         [.i32 (if darkTheme then 1 else 0), .ext contentFn]),
       .ext (.providedApplied true)],
      {}, { localThemeApplied := false },
      .i32 (if darkTheme then 1 else 0), .ext contentFn, .ext .composer, .i32 0) := by
  cases darkTheme <;> jvm_rfl

private theorem umTcr_composeLifeTheme_1_phase2
    (darkTheme : Bool) (contentFn : UmTcrExt) (rest : Nat → UmTcrVal)
    (objs1 : Array (Jvm.HeapObj UmTcrExt)) (hp1 : UmTcrHeap) :
    let jh1 : Jvm.JvmHeap UmTcrExt := { objects := objs1, statics := [] }
    (Jvm.runJvmResFast umTcrLayer3Hooks 200 ThemeKt_ComposeLifeTheme_1_prog 127
        (ThemeKt_ComposeLifeTheme_1_prog.drop 127)
        ⟨127, [],
         umTcrOverrideLocals
           [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext contentFn), (2, .ext .composer), (3, .i32 0)]
           rest,
         jh1, hp1⟩).map (fun p => (p.1, p.2.heap)) =
      some (.unit, hp1) := by
  intro jh1; cases darkTheme <;> jvm_rfl

private theorem umTcr_composeLifeTheme_1_of_lam1
    (darkTheme : Bool) (contentFn : UmTcrExt)
    (objs1 : Array (Jvm.HeapObj UmTcrExt)) (hp1 : UmTcrHeap)
    (hLam1 : umTcrEvalVoid umTcrLayer2Hooks 160 ThemeKt_ComposeLifeTheme_lambda_1_prog
      [.i32 (if darkTheme then 1 else 0), .ext contentFn, .ext .composer, .i32 0]
      {} { localThemeApplied := true } = some ({ objects := objs1, statics := [] }, hp1)) :
    ∃ endSt,
      Jvm.runJvmRes umTcrLayer3Hooks 300 ThemeKt_ComposeLifeTheme_1_prog
        (umTcrInitState
          [(0, .i32 (if darkTheme then 1 else 0)),
           (1, .ext contentFn),
           (2, .ext .composer), (3, .i32 0)]
          { localThemeApplied := false }) =
        some (.unit, endSt) ∧
      endSt.heap = hp1 := by
  have h1 := umTcr_composeLifeTheme_1_phase1 darkTheme contentFn
  cases hs : Jvm.stepFastN umTcrLayer3Hooks 99 300 ThemeKt_ComposeLifeTheme_1_prog 0
      ThemeKt_ComposeLifeTheme_1_prog
      (umTcrInitState
        [(0, .i32 (if darkTheme then 1 else 0)),
         (1, .ext contentFn),
         (2, .ext .composer), (3, .i32 0)]
        { localThemeApplied := false }) with
  | none => simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp, hL0, hL1, hL2, hL3⟩
      have hLocEq : mlocs = umTcrOverrideLocals
          [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext contentFn), (2, .ext .composer), (3, .i32 0)]
          mlocs :=
        umTcr_eq_overrideLocals _ mlocs (by simp [hL0, hL1, hL2, hL3])
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrLayer3Hooks 99 300
        ThemeKt_ComposeLifeTheme_1_prog 0 ThemeKt_ComposeLifeTheme_1_prog _ _ _ _ _ hs
      have hTargetSz :
          ("REF_invokeStatic com/alexvanyo/composelife/ui/mobile/ThemeKt.ComposeLifeTheme$lambda$1:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;").utf8ByteSize = 171 := by
        jvm_rfl
      have hContent126 :
          umTcrLayer3Disp.runComposableFn
            (.composableLambda
              "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/ThemeKt.ComposeLifeTheme$lambda$1:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
              [.i32 (if darkTheme then 1 else 0), .ext contentFn])
            [.ext .composer, .i32 0] {} { localThemeApplied := true } =
          some ({ objects := objs1, statics := [] }, hp1) := by
        rw [umTcrLayer3Disp_run, umTcrRunLayer3Composable_size171_twoCap _ hTargetSz]
        exact hLam1
      have hStep126 :=
        umTcr_stepInvokeStatic_compLocalProvider_applied umTcrLayer3Disp 126 48 true
          (.composableLambda
            "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/ThemeKt.ComposeLifeTheme$lambda$1:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
            [.i32 (if darkTheme then 1 else 0), .ext contentFn])
          [] mlocs {} { objects := objs1, statics := [] } { localThemeApplied := false } hp1 hContent126
      have hMap :
          (Jvm.runJvmResFast umTcrLayer3Hooks 300 ThemeKt_ComposeLifeTheme_1_prog 0
              ThemeKt_ComposeLifeTheme_1_prog
              (umTcrInitState
                [(0, .i32 (if darkTheme then 1 else 0)),
                 (1, .ext contentFn),
                 (2, .ext .composer), (3, .i32 0)]
                { localThemeApplied := false })).map (fun p => (p.1, p.2.heap)) =
            some (.unit, hp1) := by
        rw [hFast, hJh, hHp, umTcr_composeLifeTheme_1_drop126,
          Jvm.runJvmResFast_invokestatic_step umTcrLayer3Hooks (f := 200) hStep126]
        have hStEq : (⟨127, [], mlocs, { objects := objs1, statics := [] }, hp1⟩ : UmTcrState) =
            ⟨127, [], umTcrOverrideLocals
              [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext contentFn), (2, .ext .composer), (3, .i32 0)]
              mlocs, { objects := objs1, statics := [] }, hp1⟩ :=
          congrArg (fun l => (⟨127, [], l, { objects := objs1, statics := [] }, hp1⟩ : UmTcrState)) hLocEq
        rw [hStEq]
        exact umTcr_composeLifeTheme_1_phase2 darkTheme contentFn mlocs objs1 hp1
      cases hr : Jvm.runJvmResFast umTcrLayer3Hooks 300 ThemeKt_ComposeLifeTheme_1_prog 0
          ThemeKt_ComposeLifeTheme_1_prog
          (umTcrInitState
            [(0, .i32 (if darkTheme then 1 else 0)),
             (1, .ext contentFn),
             (2, .ext .composer), (3, .i32 0)]
            { localThemeApplied := false }) with
      | none => simp [hr] at hMap
      | some q =>
        rcases q with ⟨rv, endSt⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨rfl, hh⟩
        exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hh⟩

/-- Fail-closed negative witness: `ComposeLifeTheme` -> `MaterialTheme` does NOT fabricate an opaque
    `Surface` frame; running bare `ComposeLifeTheme { LabeledSwitch(...) }` with `frames = []`
    installs the real color scheme AND actively fails both `allTextsRoleSound` and `allTextsWcagAA`. -/
theorem umTcr_neg_composeLifeTheme_withoutSurface_fails
    (darkTheme : Bool) (label : String) :
    ∃ endSt,
      Jvm.runJvmRes umTcrLayer3Hooks 300 ThemeKt_ComposeLifeTheme_1_prog
        (umTcrInitState
          [(0, .i32 (if darkTheme then 1 else 0)),
           (1, .ext (.runLabeledSwitch label true true)),
           (2, .ext .composer), (3, .i32 0)]
          { localThemeApplied := false }) =
        some (.unit, endSt) ∧
      endSt.heap.installedScheme = some (m3DefaultColorScheme darkTheme) ∧
      endSt.heap.localThemeApplied = true ∧
      endSt.heap.theme.frames = [] ∧
      endSt.heap.theme.allTextsRoleSound = false ∧
      endSt.heap.theme.allTextsWcagAA = false := by
  let hpMid : UmTcrHeap :=
    { localThemeApplied := true
      installedScheme := some (m3DefaultColorScheme darkTheme)
      theme := { scheme := m3DefaultColorScheme darkTheme, frames := [], emittedTexts := [] } }
  let hpExp : UmTcrHeap :=
    { hpMid with theme := hpMid.theme.recordText label none none true 14 false }
  have hContent :
      umTcrRunLayer2Composable (.runLabeledSwitch label true true) [.ext .composer, .i32 0]
        { objects := #[.instance "androidx/compose/material3/Typography" []], statics := [] }
        hpMid =
      some ({ objects := #[.instance "androidx/compose/material3/Typography" []], statics := [] }, hpExp) := by
    exact umTcrRunLayer2Composable_of_leaf
      (umTcr_runLabeledSwitch_eval hpMid #[.instance "androidx/compose/material3/Typography" []] label true true)
  have hLam1 := umTcr_composeLifeTheme_lam1_exec darkTheme (.runLabeledSwitch label true true)
    { localThemeApplied := true } #[.instance "androidx/compose/material3/Typography" []] hpExp hContent
  rcases umTcr_composeLifeTheme_1_of_lam1 darkTheme (.runLabeledSwitch label true true)
    #[.instance "androidx/compose/material3/Typography" []] hpExp hLam1 with
    ⟨endSt, hRun, hHp⟩
  exact ⟨endSt, hRun, by simp [hHp, hpExp, hpMid], by simp [hHp, hpExp, hpMid], by simp [hHp, hpExp, hpMid, SoundThemeTrack.recordText],
    by simp [hHp, hpExp, hpMid, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame,
         SoundThemeTrack.allTextsRoleSound, SoundEmittedText.roleSound, BgProvenance.role?],
    by simp [hHp, hpExp, hpMid, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame,
         SoundThemeTrack.allTextsWcagAA, SoundEmittedText.wcagAA, BgProvenance.concreteRgba?]⟩

private theorem umTcrArgsToSlots_ld10 (listLabel detailLabel : String) :
    umTcrArgsToSlots 0
      [.i32 1, .i32 0,
       .ext (.runLabeledSwitch listLabel true true),
       .ext (.runLabeledSwitch detailLabel false true),
       .ext (.lambdaVal "onBack" []), .ext (.modifier []),
       .ext .composer, .i32 0, .i32 0] =
    [(0, .i32 1), (1, .i32 0),
     (2, .ext (.runLabeledSwitch listLabel true true)),
     (3, .ext (.runLabeledSwitch detailLabel false true)),
     (4, .ext (.lambdaVal "onBack" [])), (5, .ext (.modifier [])),
     (6, .ext .composer), (7, .i32 0), (8, .i32 0)] := rfl

private theorem umTcr_ld_outer_10_map
    (s : M3ColorSchemeModel) (frames : List SoundSurfaceFrame)
    (locApplied : Bool) (instScheme : Option M3ColorSchemeModel)
    (objs : Array (Jvm.HeapObj UmTcrExt)) (listLabel detailLabel : String) :
    let tr0 : SoundThemeTrack := { scheme := s, frames := frames, emittedTexts := [] }
    let hp0 : UmTcrHeap := { theme := tr0, localThemeApplied := locApplied, installedScheme := instScheme }
    (Jvm.runJvmResFast umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        (umTcrInitState
          (umTcrArgsToSlots 0
            [.i32 1, .i32 0,
             .ext (.runLabeledSwitch listLabel true true),
             .ext (.runLabeledSwitch detailLabel false true),
             .ext (.lambdaVal "onBack" []), .ext (.modifier []),
             .ext .composer, .i32 0, .i32 0])
          hp0 { objects := objs, statics := [] })).map
      (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
      some (.unit,
        { objects := objs.push (.objArray "java/lang/Object" #[]), statics := [] },
        { hp0 with
          deferredCalls :=
            [(356, umTcrLd1PaneArgs6 true listLabel detailLabel, tr0.enterOpaqueSurface .surface)] }) := by
  intro tr0 hp0; jvm_rfl

private theorem umTcrRunLayer2Composable_ldSinglePane
    (listLabel detailLabel : String) (callArgs : List UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    umTcrRunLayer2Composable (.runListDetailPaneScaffoldSinglePane listLabel detailLabel) callArgs jh hp =
      umTcrEvalVoid umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        [.i32 1, .i32 0,
         .ext (.runLabeledSwitch listLabel true true),
         .ext (.runLabeledSwitch detailLabel false true),
         .ext (.lambdaVal "onBack" []), .ext (.modifier []),
         .ext .composer, .i32 0, .i32 0] jh hp := rfl

private theorem umTcr_composeLifeTheme_ldSinglePane_content
    (s : M3ColorSchemeModel) (label placeholder : String) :
    let trEmpty : SoundThemeTrack := { scheme := s, frames := [], emittedTexts := [] }
    let hpMid : UmTcrHeap :=
      { localThemeApplied := true
        installedScheme := some s
        theme := trEmpty }
    let hpExp : UmTcrHeap :=
      { hpMid with
        deferredCalls :=
          [(356, umTcrLd1PaneArgs6 true label placeholder, trEmpty.enterOpaqueSurface .surface)] }
    let objsEnd : Array (Jvm.HeapObj UmTcrExt) :=
      #[.instance "androidx/compose/material3/Typography" [], .objArray "java/lang/Object" #[]]
    umTcrRunLayer2Composable (.runListDetailPaneScaffoldSinglePane label placeholder)
      [.ext .composer, .i32 0]
      { objects := #[.instance "androidx/compose/material3/Typography" []], statics := [] }
      hpMid =
    some ({ objects := objsEnd, statics := [] }, hpExp) := by
  intro trEmpty hpMid hpExp objsEnd
  rw [umTcrRunLayer2Composable_ldSinglePane]
  have hMap := umTcr_ld_outer_10_map s [] true (some s)
    #[.instance "androidx/compose/material3/Typography" []] label placeholder
  exact umTcrEvalVoid_of_map hMap

theorem umTcr_composeLifeTheme_endToEnd_wcagAA
    (darkTheme : Bool) (label placeholder : String) :
    ∃ stTheme args6 tr6 stMid args62 tr62 stInner,
      Jvm.runJvmRes umTcrLayer3Hooks 300 ThemeKt_ComposeLifeTheme_1_prog
        (umTcrInitState
          [(0, .i32 (if darkTheme then 1 else 0)),
           (1, .ext (.runListDetailPaneScaffoldSinglePane label placeholder)),
           (2, .ext .composer), (3, .i32 0)]
          { localThemeApplied := false }) =
        some (.unit, stTheme) ∧
      stTheme.heap.installedScheme = some (m3DefaultColorScheme darkTheme) ∧
      stTheme.heap.localThemeApplied = true ∧
      stTheme.heap.deferredCalls = [(356, args6, tr6)] ∧
      Jvm.runJvmRes umTcrLayer2Hooks 400 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (umTcrInitState (umTcrArgsToSlots 0 args6) { theme := tr6 }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.deferredCalls = [(238, args62, tr62)] ∧
      Jvm.runJvmRes umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
        (umTcrInitState (umTcrArgsToSlots 0 args62) { theme := tr62 }) =
        some (.ext .unitObj, stInner) ∧
      stInner.heap.theme.allTextsRoleSound = true ∧
      stInner.heap.theme.allTextsWcagAA = true := by
  let hpMid : UmTcrHeap :=
    { localThemeApplied := true
      installedScheme := some (m3DefaultColorScheme darkTheme)
      theme := { scheme := m3DefaultColorScheme darkTheme, frames := [], emittedTexts := [] } }
  let hpExp : UmTcrHeap :=
    { hpMid with
      deferredCalls :=
        [(356, umTcrLd1PaneArgs6 true label placeholder,
          SoundThemeTrack.init (m3DefaultColorScheme darkTheme))] }
  let objsEnd : Array (Jvm.HeapObj UmTcrExt) :=
    #[.instance "androidx/compose/material3/Typography" [], .objArray "java/lang/Object" #[]]
  have hSurfOp : ((composeColorToRgba (m3DefaultColorScheme darkTheme).surface).a == 255) = true :=
    beq_iff_eq.mpr (umTcr_m3Default_role_opaque darkTheme .surface)
  have hContent0 := umTcr_composeLifeTheme_ldSinglePane_content (m3DefaultColorScheme darkTheme) label placeholder
  have hContent :
      umTcrRunLayer2Composable (.runListDetailPaneScaffoldSinglePane label placeholder)
        [.ext .composer, .i32 0]
        { objects := #[.instance "androidx/compose/material3/Typography" []], statics := [] }
        hpMid =
      some ({ objects := objsEnd, statics := [] }, hpExp) := by
    simpa [hpExp, hpMid, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
      SoundThemeTrack.currentFrame, m3ContentRoleFor, M3ColorSchemeModel.colorOfRole, hSurfOp] using hContent0
  have hLam1 := umTcr_composeLifeTheme_lam1_exec darkTheme
    (.runListDetailPaneScaffoldSinglePane label placeholder)
    { localThemeApplied := true } objsEnd hpExp hContent
  rcases umTcr_composeLifeTheme_1_of_lam1 darkTheme
    (.runListDetailPaneScaffoldSinglePane label placeholder)
    objsEnd hpExp hLam1 with
    ⟨stTheme, hr1, hHp⟩
  rcases umTcr_ld_1pane_stage2_eval (SoundThemeTrack.init (m3DefaultColorScheme darkTheme)) true label placeholder with
    ⟨stMid, hr2, hd2⟩
  rcases umTcr_ld_1pane_stage3_eval (SoundThemeTrack.init (m3DefaultColorScheme darkTheme)) true label placeholder with
    ⟨stInner, hr3, hTexts⟩
  have hOk := umTcr_opaqueRole_roleSound_and_wcagAA darkTheme label .surface .onSurface rfl 14 false
  exact ⟨stTheme, _, _, stMid, _, _, stInner, hr1,
    by simp [hHp, hpExp, hpMid], by simp [hHp, hpExp, hpMid], by simp [hHp, hpExp, hpMid],
    hr2, hd2, hr3,
    by simpa [SoundThemeTrack.allTextsRoleSound, hTexts, SoundThemeTrack.init,
         SoundThemeTrack.enterOpaqueSurface, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame,
         m3ContentRoleFor, hSurfOp, M3ColorSchemeModel.colorOfRole] using hOk.1,
    by simpa [SoundThemeTrack.allTextsWcagAA, hTexts, SoundThemeTrack.init,
         SoundThemeTrack.enterOpaqueSurface, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame,
         m3ContentRoleFor, hSurfOp, M3ColorSchemeModel.colorOfRole] using hOk.2⟩

private theorem umTcr_composeLifeTheme_1_drop98 :
    ThemeKt_ComposeLifeTheme_1_prog.drop 98 =
      .invokeinterface "kotlin/jvm/functions/Function2" "invoke"
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" ::
      ThemeKt_ComposeLifeTheme_1_prog.drop 99 := rfl

private theorem umTcr_composeLifeTheme_1_alreadyApplied_phase1
    (s : M3ColorSchemeModel) (darkTheme : Bool) (contentFn : UmTcrExt) :
    (Jvm.stepFastN umTcrLayer3Hooks 90 200 ThemeKt_ComposeLifeTheme_1_prog 0
        ThemeKt_ComposeLifeTheme_1_prog
        (umTcrInitState
          [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext contentFn),
           (2, .ext .composer), (3, .i32 0)]
          { localThemeApplied := true, theme := SoundThemeTrack.init s })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 p.2.2.2.locals 0, p.2.2.2.locals 1, p.2.2.2.locals 2, p.2.2.2.locals 3)) =
    some (110, 98, ThemeKt_ComposeLifeTheme_1_prog.drop 98, 98,
      [.boxedInt 4, .ext .composer, .ext contentFn],
      {}, { localThemeApplied := true, theme := SoundThemeTrack.init s },
      .i32 (if darkTheme then 1 else 0), .ext contentFn, .ext .composer, .i32 0) := by
  cases darkTheme <;> jvm_rfl

private theorem umTcr_composeLifeTheme_1_alreadyApplied_phase2
    (darkTheme : Bool) (contentFn : UmTcrExt) (rest : Nat → UmTcrVal) (hp1 : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrLayer3Hooks 109 ThemeKt_ComposeLifeTheme_1_prog 99
        (ThemeKt_ComposeLifeTheme_1_prog.drop 99)
        ⟨99, [.ext .unitObj],
         umTcrOverrideLocals
           [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext contentFn), (2, .ext .composer), (3, .i32 0)]
           rest,
         {}, hp1⟩).map (fun p => (p.1, p.2.heap)) =
      some (.unit, hp1) := by
  cases darkTheme <;> jvm_rfl

theorem umTcr_composeLifeTheme_alreadyApplied_preserves_roleSound
    (s : M3ColorSchemeModel) (darkTheme : Bool) (label : String) :
    ∃ endSt,
      Jvm.runJvmRes umTcrLayer3Hooks 200 ThemeKt_ComposeLifeTheme_1_prog
        (umTcrInitState
          [(0, .i32 (if darkTheme then 1 else 0)),
           (1, .ext (.runLabeledSwitch label true true)),
           (2, .ext .composer), (3, .i32 0)]
          { localThemeApplied := true, theme := SoundThemeTrack.init s }) =
        some (.unit, endSt) ∧
      endSt.heap.installedScheme = none ∧
      endSt.heap.theme.allTextsRoleSound = true := by
  let hp0 : UmTcrHeap := { localThemeApplied := true, theme := SoundThemeTrack.init s }
  let hp1 : UmTcrHeap := { hp0 with theme := hp0.theme.recordText label none none true 14 false }
  have h1 := umTcr_composeLifeTheme_1_alreadyApplied_phase1 s darkTheme (.runLabeledSwitch label true true)
  cases hs : Jvm.stepFastN umTcrLayer3Hooks 90 200 ThemeKt_ComposeLifeTheme_1_prog 0
      ThemeKt_ComposeLifeTheme_1_prog
      (umTcrInitState
        [(0, .i32 (if darkTheme then 1 else 0)),
         (1, .ext (.runLabeledSwitch label true true)),
         (2, .ext .composer), (3, .i32 0)]
        hp0) with
  | none =>
    dsimp only [hp0] at hs
    simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      dsimp only [hp0] at hs
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp, hL0, hL1, hL2, hL3⟩
      have hLocEq : mlocs = umTcrOverrideLocals
          [(0, .i32 (if darkTheme then 1 else 0)),
           (1, .ext (.runLabeledSwitch label true true)), (2, .ext .composer), (3, .i32 0)] mlocs :=
        umTcr_eq_overrideLocals _ mlocs (by simp [hL0, hL1, hL2, hL3])
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrLayer3Hooks 90 200
        ThemeKt_ComposeLifeTheme_1_prog 0 ThemeKt_ComposeLifeTheme_1_prog _ _ _ _ _ hs
      have hFn :
          umTcrLayer3Disp.runComposableFn (.runLabeledSwitch label true true) [.ext .composer, .i32 4] {} hp0 =
            some ({}, hp1) := by
        rw [umTcrLayer3Disp_run]
        exact umTcrRunLayer3Composable_of_layer2
          (umTcrRunLayer2Composable_of_leaf
            (umTcr_runLabeledSwitch_eval_empty hp0 label true true [.ext .composer, .i32 4]))
      have hStep98 := Jvm.runJvmResFast_invokeinterface_step umTcrLayer3Hooks (f := 109)
        (prog := ThemeKt_ComposeLifeTheme_1_prog) (pc := 98) (pc0 := 98)
        (rest := ThemeKt_ComposeLifeTheme_1_prog.drop 99)
        (umTcr_stepInvokeInterface_fn2 umTcrLayer3Disp 98 4 (.runLabeledSwitch label true true)
          [] mlocs {} {} hp0 hp1 hFn)
      have hMap :
          (Jvm.runJvmResFast umTcrLayer3Hooks 200 ThemeKt_ComposeLifeTheme_1_prog 0
              ThemeKt_ComposeLifeTheme_1_prog
              (umTcrInitState
                [(0, .i32 (if darkTheme then 1 else 0)),
                 (1, .ext (.runLabeledSwitch label true true)),
                 (2, .ext .composer), (3, .i32 0)]
                hp0)).map (fun p => (p.1, p.2.heap)) =
            some (.unit, hp1) := by
        rw [hFast, hJh, hHp, umTcr_composeLifeTheme_1_drop98, hStep98]
        have hStEq : (⟨99, [.ext .unitObj], mlocs, {}, hp1⟩ : UmTcrState) =
            ⟨99, [.ext .unitObj],
             umTcrOverrideLocals
               [(0, .i32 (if darkTheme then 1 else 0)),
                (1, .ext (.runLabeledSwitch label true true)), (2, .ext .composer), (3, .i32 0)] mlocs,
             {}, hp1⟩ :=
          congrArg (fun l => (⟨99, [.ext .unitObj], l, {}, hp1⟩ : UmTcrState)) hLocEq
        rw [hStEq]
        exact umTcr_composeLifeTheme_1_alreadyApplied_phase2 darkTheme (.runLabeledSwitch label true true) mlocs hp1
      cases hr : Jvm.runJvmResFast umTcrLayer3Hooks 200 ThemeKt_ComposeLifeTheme_1_prog 0
          ThemeKt_ComposeLifeTheme_1_prog
          (umTcrInitState
            [(0, .i32 (if darkTheme then 1 else 0)),
             (1, .ext (.runLabeledSwitch label true true)),
             (2, .ext .composer), (3, .i32 0)]
            hp0) with
      | none => simp [hr] at hMap
      | some q =>
        rcases q with ⟨rv, endSt⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨rfl, hh⟩
        exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr,
          by simp [hh, hp1, hp0],
          by simp [hh, hp1, hp0, SoundThemeTrack.init, SoundThemeTrack.recordText,
               SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound,
               SoundEmittedText.roleSound, BgProvenance.role?, m3RoleCompatible, m3ContentRoleFor]⟩

/-! ### Section 3.2: `LabeledSwitch` Cross-Platform Role Soundness & Desktop Exact WCAG 2.1 AA -/

private theorem umTcr_labeledSwitch_exec_clean
    (tr0 : SoundThemeTrack) (glAlpha : Option Float32)
    (label : String) (checked enabled : Bool) :
    ∃ endSt,
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 (if checked then 1 else 0)),
           (2, .ext (.lambdaVal "onCheckedChange" [])), (3, .ext (.modifier [])),
           (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := tr0, graphicsLayerAlpha := glAlpha }) =
        some (.unit, endSt) ∧
      endSt.heap.theme.emittedTexts = (tr0.recordText label none none true 14 false).emittedTexts := by
  rcases umTcr_labeledSwitch_runJvmResFast { theme := tr0, graphicsLayerAlpha := glAlpha } #[]
    label checked enabled [] with ⟨endSt, hRun, _, hHp⟩
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hRun,
    by simp [hHp, umTcrApplyModOps, umTcrExitModOps]⟩

private theorem umTcr_labeledSwitch_exec_oneMod
    (tr0 : SoundThemeTrack) (op : UmTcrModOp) (label : String) :
    ∃ endSt,
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 1),
           (2, .ext (.lambdaVal "onCheckedChange" [])), (3, .ext (.modifier [op])),
           (4, .i32 1), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := tr0 }) =
        some (.unit, endSt) ∧
      endSt.heap.theme.emittedTexts =
        ((umTcrApplyModOps tr0 [op]).recordText label none none true 14 false).exitFrame.emittedTexts := by
  rcases umTcr_labeledSwitch_runJvmResFast { theme := tr0 } #[] label true true [op] with
    ⟨endSt, hRun, _, hHp⟩
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hRun,
    by simp [hHp, umTcrExitModOps]⟩

private theorem umTcr_labeledSwitch_exec
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cRole : M3ColorRole) (cCol : UInt64)
    (label : String) (checked enabled : Bool) :
    ∃ endSt,
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 (if checked then 1 else 0)),
           (2, .ext (.lambdaVal "onCheckedChange" [])), (3, .ext (.modifier [])),
           (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := umTcrTrackOnBg s bg cRole cCol }) =
        some (.unit, endSt) ∧
      endSt.heap.theme.emittedTexts =
        [ { label := label
            bg := bg
            fgRole := some cRole
            fgColor := cCol
            enabled := true
            ancestorOpaque := true
            fontSizeSp := 14
            isBold := false } ] := by
  rcases umTcr_labeledSwitch_exec_clean (umTcrTrackOnBg s bg cRole cCol) none label checked enabled with
    ⟨endSt, hRun, hTexts⟩
  exact ⟨endSt, hRun, by simpa [umTcrTrackOnBg, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame] using hTexts⟩

theorem umTcr_labeledSwitch_crossPlatform_roleSound
    (s : M3ColorSchemeModel) (bgRole cRole : M3ColorRole)
    (hCompat : m3RoleCompatible bgRole cRole = true)
    (label : String) (checked enabled : Bool) :
    ∃ endSt,
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 (if checked then 1 else 0)),
           (2, .ext (.lambdaVal "onCheckedChange" [])), (3, .ext (.modifier [])),
           (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := umTcrTrackOnRole s bgRole cRole }) =
        some (.unit, endSt) ∧
      endSt.heap.theme.allTextsRoleSound = true := by
  rcases umTcr_labeledSwitch_exec s (.m3OpaqueRole bgRole (s.colorOfRole bgRole)) cRole (s.colorOfRole cRole)
    label checked enabled with ⟨endSt, hRun, hTexts⟩
  refine ⟨endSt, hRun, ?_⟩
  simp [SoundThemeTrack.allTextsRoleSound, hTexts, SoundEmittedText.roleSound,
    BgProvenance.role?, hCompat]

theorem umTcr_labeledSwitch_desktop_wcagAA
    (darkTheme : Bool) (label : String) (checked enabled : Bool)
    (bgRole cRole : M3ColorRole) (hCompat : m3RoleCompatible bgRole cRole = true)
    (a : Nat) (ha : a ≤ 39) :
    let s := m3DefaultColorScheme darkTheme
    (∃ endSt,
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 (if checked then 1 else 0)),
           (2, .ext (.lambdaVal "onCheckedChange" [])), (3, .ext (.modifier [])),
           (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := umTcrTrackOnRole s bgRole cRole }) =
        some (.unit, endSt) ∧
      endSt.heap.theme.allTextsRoleSound = true ∧
      endSt.heap.theme.allTextsWcagAA = true) ∧
    (∃ endStTonal,
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 (if checked then 1 else 0)),
           (2, .ext (.lambdaVal "onCheckedChange" [])), (3, .ext (.modifier [])),
           (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := umTcrTrackOnTonalSurface s a }) =
        some (.unit, endStTonal) ∧
      endStTonal.heap.theme.allTextsRoleSound = true ∧
      endStTonal.heap.theme.allTextsWcagAA = true) := by
  intro s
  rcases umTcr_labeledSwitch_exec s (.m3OpaqueRole bgRole (s.colorOfRole bgRole)) cRole (s.colorOfRole cRole)
    label checked enabled with ⟨endSt, hRun1, hTexts1⟩
  rcases umTcr_labeledSwitch_exec s (.m3TonalSurface s.surface s.surfaceTint a) .onSurface s.onSurface
    label checked enabled with ⟨endStTonal, hRun2, hTexts2⟩
  have hOk1 := umTcr_opaqueRole_roleSound_and_wcagAA darkTheme label bgRole cRole hCompat 14 false
  have hOk2 := umTcr_tonalSurface_roleSound_and_wcagAA darkTheme label a ha false 14 false
  exact
    ⟨⟨endSt, hRun1,
      by simpa [SoundThemeTrack.allTextsRoleSound, hTexts1, M3ColorSchemeModel.colorOfRole] using hOk1.1,
      by simpa [SoundThemeTrack.allTextsWcagAA, hTexts1, M3ColorSchemeModel.colorOfRole] using hOk1.2⟩,
     ⟨endStTonal, hRun2,
      by simpa [SoundThemeTrack.allTextsRoleSound, hTexts2, M3ColorSchemeModel.colorOfRole] using hOk2.1,
      by simpa [SoundThemeTrack.allTextsWcagAA, hTexts2, M3ColorSchemeModel.colorOfRole] using hOk2.2⟩⟩

/-! ### Section 3.3: `LabeledSlider` Cross-Platform Role Soundness & Desktop Exact WCAG 2.1 AA -/

private def umTcrPrefixLocals {α : Type} (n : Nat) (f rest : Nat → α) (k : Nat) : α :=
  if k < n then f k else rest k

private theorem umTcr_eq_prefixLocals {α : Type} (n : Nat) (locs f : Nat → α)
    (h : (List.range n).map locs = (List.range n).map f) :
    locs = umTcrPrefixLocals n f locs := by
  funext k
  unfold umTcrPrefixLocals
  split
  · rename_i hk
    have h1 := congrArg (fun l => l[k]?) h
    simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at h1
    exact h1
  · rfl

private def umTcrLabeledSliderSlots (label : String) (v lo hi : Float32) (enabled : Bool) :
    List (Nat × UmTcrVal) :=
  [(0, .str label),
   (1, .ext (.boxedF32 v)),
   (2, .ext (.lambdaVal "onValueChange" [])),
   (3, .ext (.closedFloatRange lo hi)),
   (4, .ext .identityBijection),
   (5, .ext (.modifier [])),
   (6, .i32 (if enabled then 1 else 0)),
   (7, .i32 0),
   (8, .null),
   (9, .ext .interactionSource),
   (10, .ext .sliderColors),
   (11, .ext (.composableLambda
     "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt.LabeledSlider$lambda$4:(Ljava/lang/String;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
     [.str label])),
   (12, .ext (.composableLambda "LabeledSlider$overlay" [])),
   (13, .ext .composer), (14, .i32 0), (15, .i32 0), (16, .i32 0)]

private def umTcrSliderHooks : Jvm.JvmHooks UmTcrExt UmTcrHeap :=
  umTcrMkHooks
    { runStepsToTickFractions := umTcrEvalVal umTcrBaseHooks 60 LabeledSliderKt_stepsToTickFractions_prog
      runToSliderVal := umTcrEvalVal umTcrBaseHooks 60 LabeledSliderKt_toSlider_prog
      runToSliderRange := umTcrEvalVal umTcrToSliderValHooks 80 LabeledSliderKt_toSlider_1_prog
      runComposableFn := fun fn callArgs jh hp =>
        match fn with
        | .composableLambda target caps | .lambdaVal target caps =>
          umTcrRecordDeferred target caps callArgs jh hp
        | _ => none }

private def umTcrSliderLocsAt650 (label : String) (v lo hi : Float32) (enabled : Bool) :
    Nat → UmTcrVal
  | 0 => .str label
  | 1 => .ext (.boxedF32 v)
  | 2 => .ext (.lambdaVal "onValueChange" [])
  | 3 => .ext (.closedFloatRange lo hi)
  | 4 => .ext .identityBijection
  | 5 => .ext (.modifier [])
  | 6 => .i32 (if enabled then 1 else 0)
  | 8 => .null
  | 9 => .ext .interactionSource
  | 10 => .ext .sliderColors
  | 11 => .ext (.composableLambda
      "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt.LabeledSlider$lambda$4:(Ljava/lang/String;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
      [.str label])
  | 12 => .ext (.composableLambda "LabeledSlider$overlay" [])
  | 13 => .ext .composer
  | 17 => .i32 613566756
  | 18 => .i32 292
  | 19 => .ext (.optionList [])
  | 20 => .f32 v
  | 21 => .ext (.closedFloatRange lo hi)
  | 22 => .ext (.modifier [])
  | 23 => .ext (.arrangement "Top")
  | 24 => .ext (.alignment "Start")
  | 25 => .ext .composer
  | 26 => .i32 4
  | 28 => .ext (.measurePolicy "Column")
  | 29 => .ext (.modifier [])
  | 30 => .ext (.measurePolicy "Column")
  | 31 => .ext .composer
  | 32 => .i32 32
  | 35 => .ext .compositionLocalMap
  | 36 => .ext (.modifier [])
  | 37 => .ext .composeUiNodeConstructor
  | 38 => .ext .composer
  | 41 => .ext .composer
  | _ => .i32 0

private def umTcrSliderStateAt650 (rest : Nat → UmTcrVal)
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cRole : M3ColorRole) (cCol : UInt64)
    (label : String) (v lo hi : Float32) (enabled : Bool) : UmTcrState :=
  { pc := 650
    stack := []
    locals := umTcrPrefixLocals 42 (umTcrSliderLocsAt650 label v lo hi enabled) rest
    jvmHeap := {}
    heap := { theme := umTcrTrackOnBg s bg cRole cCol, nodeModDepthStack := [0] } }

private theorem umTcr_labeledSlider_phase1_true
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cRole : M3ColorRole) (cCol : UInt64)
    (label : String) (v lo hi : Float32) :
    (Jvm.stepFastN umTcrSliderHooks 492 1600 LabeledSliderKt_LabeledSlider_1_prog 0
        LabeledSliderKt_LabeledSlider_1_prog
        (umTcrInitState (umTcrLabeledSliderSlots label v lo hi true)
          { theme := umTcrTrackOnBg s bg cRole cCol })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 (List.range 42).map p.2.2.2.locals)) =
    some (1108, 650, LabeledSliderKt_LabeledSlider_1_prog.drop 650, 650, [], {},
          { theme := umTcrTrackOnBg s bg cRole cCol, nodeModDepthStack := [0] },
          (List.range 42).map (umTcrSliderLocsAt650 label v lo hi true)) := by
  jvm_rfl

private theorem umTcr_labeledSlider_phase1_false
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cRole : M3ColorRole) (cCol : UInt64)
    (label : String) (v lo hi : Float32) :
    (Jvm.stepFastN umTcrSliderHooks 492 1600 LabeledSliderKt_LabeledSlider_1_prog 0
        LabeledSliderKt_LabeledSlider_1_prog
        (umTcrInitState (umTcrLabeledSliderSlots label v lo hi false)
          { theme := umTcrTrackOnBg s bg cRole cCol })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 (List.range 42).map p.2.2.2.locals)) =
    some (1108, 650, LabeledSliderKt_LabeledSlider_1_prog.drop 650, 650, [], {},
          { theme := umTcrTrackOnBg s bg cRole cCol, nodeModDepthStack := [0] },
          (List.range 42).map (umTcrSliderLocsAt650 label v lo hi false)) := by
  jvm_rfl

private theorem umTcr_labeledSlider_drop1062 :
    LabeledSliderKt_LabeledSlider_1_prog.drop 1062 =
      .invokestatic "com/alexvanyo/composelife/ui/mobile/component/PlatformSlider_nonAndroidKt"
        "PlatformSlider" umTcrPlatformSliderDesc ::
      LabeledSliderKt_LabeledSlider_1_prog.drop 1063 := rfl

private def umTcrSliderTailLocs (label : String) (v lo hi : Float32) (enabled : Bool) :
    List (Nat × UmTcrVal) :=
  umTcrLabeledSliderSlots label v lo hi enabled ++
  [(18, .i32 292),
   (25, .ext .composer), (31, .ext .composer), (38, .ext .composer), (44, .ext .composer),
   (47, .ext .composer), (53, .ext .composer), (61, .ext .composer), (68, .ext .composer),
   (74, .ext .composer), (77, .ext .composer)]

private theorem umTcr_labeledSlider_phase2a (rest : Nat → UmTcrVal)
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cRole : M3ColorRole) (cCol : UInt64)
    (label : String) (v lo hi : Float32) (enabled : Bool) :
    let tr0 := umTcrTrackOnBg s bg cRole cCol
    (Jvm.stepFastN umTcrSliderHooks 377 1108 LabeledSliderKt_LabeledSlider_1_prog 650
        (LabeledSliderKt_LabeledSlider_1_prog.drop 650)
        (umTcrSliderStateAt650 rest s bg cRole cCol label v lo hi enabled)).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack.length, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 (umTcrSliderTailLocs label v lo hi enabled).map (fun q => p.2.2.2.locals q.1))) =
    some (731, 1062, LabeledSliderKt_LabeledSlider_1_prog.drop 1062, 1062, 12, {},
      { theme := tr0
        nodeModDepthStack := [0, 0]
        deferredCalls := [(171, [.str label, .ext .composer, .i32 4], tr0)] },
      (umTcrSliderTailLocs label v lo hi enabled).map Prod.snd) := by
  intro tr0; cases enabled <;> jvm_rfl

private theorem umTcr_labeledSlider_phase2b (rest : Nat → UmTcrVal)
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cRole : M3ColorRole) (cCol : UInt64)
    (label : String) (v lo hi : Float32) (enabled : Bool) :
    let tr0 := umTcrTrackOnBg s bg cRole cCol
    (Jvm.runJvmResFast umTcrSliderHooks 730 LabeledSliderKt_LabeledSlider_1_prog 1063
        (LabeledSliderKt_LabeledSlider_1_prog.drop 1063)
        ⟨1063, [], umTcrOverrideLocals (umTcrSliderTailLocs label v lo hi enabled) rest, {},
         { theme := tr0
           nodeModDepthStack := [0, 0]
           deferredCalls := [(171, [.str label, .ext .composer, .i32 4], tr0)] }⟩).map
      (fun p => (p.1, p.2.heap.deferredCalls)) =
    some (.unit,
      [(171, [.str label, .ext .composer, .i32 4], tr0),
       (21, [.ext .composer, .i32 4], tr0)]) := by
  intro tr0; cases enabled <;> jvm_rfl

private theorem umTcr_labeledSlider_phase2 (rest : Nat → UmTcrVal)
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cRole : M3ColorRole) (cCol : UInt64)
    (label : String) (v lo hi : Float32) (enabled : Bool) :
    let tr0 := umTcrTrackOnBg s bg cRole cCol
    (Jvm.runJvmResFast umTcrSliderHooks 1108 LabeledSliderKt_LabeledSlider_1_prog 650
        (LabeledSliderKt_LabeledSlider_1_prog.drop 650)
        (umTcrSliderStateAt650 rest s bg cRole cCol label v lo hi enabled)).map
      (fun p => (p.1, p.2.heap.deferredCalls)) =
    some (.unit,
      [(171, [.str label, .ext .composer, .i32 4], tr0),
       (21, [.ext .composer, .i32 4], tr0)]) := by
  intro tr0
  have h1 := umTcr_labeledSlider_phase2a rest s bg cRole cCol label v lo hi enabled
  cases hs : Jvm.stepFastN umTcrSliderHooks 377 1108 LabeledSliderKt_LabeledSlider_1_prog 650
      (LabeledSliderKt_LabeledSlider_1_prog.drop 650)
      (umTcrSliderStateAt650 rest s bg cRole cCol label v lo hi enabled) with
  | none => simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, nextInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, hStkLen, hJh, hHp, hLocs⟩
      have hLocEq : mlocs = umTcrOverrideLocals (umTcrSliderTailLocs label v lo hi enabled) mlocs :=
        umTcr_eq_overrideLocals _ mlocs hLocs
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrSliderHooks 377 1108
        LabeledSliderKt_LabeledSlider_1_prog 650 (LabeledSliderKt_LabeledSlider_1_prog.drop 650)
        _ _ _ _ _ hs
      rcases mstk with _ | ⟨a11, _ | ⟨a10, _ | ⟨a9, _ | ⟨a8, _ | ⟨a7, _ | ⟨a6, _ | ⟨a5, _ | ⟨a4, _ | ⟨a3, _ | ⟨a2, _ | ⟨a1, _ | ⟨a0, sRest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      · simp at hStkLen
      · simp at hStkLen
      · simp at hStkLen
      · simp at hStkLen
      · simp at hStkLen
      · simp at hStkLen
      · simp at hStkLen
      · simp at hStkLen
      · simp at hStkLen
      · simp at hStkLen
      · simp at hStkLen
      · simp at hStkLen
      · have hRestNil : sRest = [] := by
          cases sRest with
          | nil => rfl
          | cons _ _ => simp at hStkLen
        subst hRestNil
        have hStep1062 := Jvm.runJvmResFast_invokestatic_step umTcrSliderHooks (f := 730)
          (prog := LabeledSliderKt_LabeledSlider_1_prog) (pc := 1062) (pc0 := 1062)
          (rest := LabeledSliderKt_LabeledSlider_1_prog.drop 1063)
          (umTcr_stepInvokeStatic_platformSlider _ 1062 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
            [] mlocs mjh mhp rfl)
        rw [hFast, umTcr_labeledSlider_drop1062, hStep1062, hJh, hHp]
        have hStEq :
            (⟨1063, [], mlocs, {},
              { theme := tr0, nodeModDepthStack := [0, 0],
                deferredCalls := [(171, [.str label, .ext .composer, .i32 4], tr0)] }⟩ : UmTcrState) =
            ⟨1063, [], umTcrOverrideLocals (umTcrSliderTailLocs label v lo hi enabled) mlocs, {},
              { theme := tr0, nodeModDepthStack := [0, 0],
                deferredCalls := [(171, [.str label, .ext .composer, .i32 4], tr0)] }⟩ :=
          congrArg (fun l => (⟨1063, [], l, {},
            { theme := tr0, nodeModDepthStack := [0, 0],
              deferredCalls := [(171, [.str label, .ext .composer, .i32 4], tr0)] }⟩ : UmTcrState)) hLocEq
        rw [hStEq]
        exact umTcr_labeledSlider_phase2b mlocs s bg cRole cCol label v lo hi enabled

private theorem umTcr_labeledSlider_phase2_true (rest : Nat → UmTcrVal)
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cRole : M3ColorRole) (cCol : UInt64)
    (label : String) (v lo hi : Float32) :
    let tr0 := umTcrTrackOnBg s bg cRole cCol
    (Jvm.runJvmResFast umTcrSliderHooks 1108 LabeledSliderKt_LabeledSlider_1_prog 650
        (LabeledSliderKt_LabeledSlider_1_prog.drop 650)
        (umTcrSliderStateAt650 rest s bg cRole cCol label v lo hi true)).map
      (fun p => (p.1, p.2.heap.deferredCalls)) =
    some (.unit,
      [(171, [.str label, .ext .composer, .i32 4], tr0),
       (21, [.ext .composer, .i32 4], tr0)]) :=
  umTcr_labeledSlider_phase2 rest s bg cRole cCol label v lo hi true

private theorem umTcr_labeledSlider_phase2_false (rest : Nat → UmTcrVal)
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cRole : M3ColorRole) (cCol : UInt64)
    (label : String) (v lo hi : Float32) :
    let tr0 := umTcrTrackOnBg s bg cRole cCol
    (Jvm.runJvmResFast umTcrSliderHooks 1108 LabeledSliderKt_LabeledSlider_1_prog 650
        (LabeledSliderKt_LabeledSlider_1_prog.drop 650)
        (umTcrSliderStateAt650 rest s bg cRole cCol label v lo hi false)).map
      (fun p => (p.1, p.2.heap.deferredCalls)) =
    some (.unit,
      [(171, [.str label, .ext .composer, .i32 4], tr0),
       (21, [.ext .composer, .i32 4], tr0)]) :=
  umTcr_labeledSlider_phase2 rest s bg cRole cCol label v lo hi false

private theorem umTcr_labeledSlider_stage1_of_phases
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cRole : M3ColorRole) (cCol : UInt64)
    (label : String) (v lo hi : Float32) (enabled : Bool)
    (h1 : (Jvm.stepFastN umTcrSliderHooks 492 1600 LabeledSliderKt_LabeledSlider_1_prog 0
        LabeledSliderKt_LabeledSlider_1_prog
        (umTcrInitState (umTcrLabeledSliderSlots label v lo hi enabled)
          { theme := umTcrTrackOnBg s bg cRole cCol })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 (List.range 42).map p.2.2.2.locals)) =
      some (1108, 650, LabeledSliderKt_LabeledSlider_1_prog.drop 650, 650, [], {},
            { theme := umTcrTrackOnBg s bg cRole cCol, nodeModDepthStack := [0] },
            (List.range 42).map (umTcrSliderLocsAt650 label v lo hi enabled)))
    (h2 : ∀ rest, (Jvm.runJvmResFast umTcrSliderHooks 1108 LabeledSliderKt_LabeledSlider_1_prog 650
        (LabeledSliderKt_LabeledSlider_1_prog.drop 650)
        (umTcrSliderStateAt650 rest s bg cRole cCol label v lo hi enabled)).map
      (fun p => (p.1, p.2.heap.deferredCalls)) =
      some (.unit,
        [(171, [.str label, .ext .composer, .i32 4], umTcrTrackOnBg s bg cRole cCol),
         (21, [.ext .composer, .i32 4], umTcrTrackOnBg s bg cRole cCol)])) :
    let tr0 := umTcrTrackOnBg s bg cRole cCol
    ∃ endSt,
      Jvm.runJvmRes umTcrSliderHooks 1600 LabeledSliderKt_LabeledSlider_1_prog
        (umTcrInitState (umTcrLabeledSliderSlots label v lo hi enabled) { theme := tr0 }) =
        some (.unit, endSt) ∧
      endSt.heap.deferredCalls =
        [(171, [.str label, .ext .composer, .i32 4], tr0),
         (21, [.ext .composer, .i32 4], tr0)] := by
  intro tr0
  cases hs : Jvm.stepFastN umTcrSliderHooks 492 1600 LabeledSliderKt_LabeledSlider_1_prog 0
      LabeledSliderKt_LabeledSlider_1_prog
      (umTcrInitState (umTcrLabeledSliderSlots label v lo hi enabled) { theme := tr0 }) with
  | none =>
    dsimp only [tr0] at hs
    simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, nextInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      dsimp only [tr0] at hs
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlocs⟩
      have hlocEq : mlocs = umTcrPrefixLocals 42 (umTcrSliderLocsAt650 label v lo hi enabled) mlocs :=
        umTcr_eq_prefixLocals 42 mlocs _ hlocs
      have hFastEq := Jvm.runJvmResFast_of_stepFastN umTcrSliderHooks 492 1600
        LabeledSliderKt_LabeledSlider_1_prog 0 LabeledSliderKt_LabeledSlider_1_prog _ 1108 650
        (LabeledSliderKt_LabeledSlider_1_prog.drop 650) _ hs
      have hMap := h2 mlocs
      have hMidEq : (⟨650, [], mlocs, {}, { theme := tr0, nodeModDepthStack := [0] }⟩ : UmTcrState) =
          umTcrSliderStateAt650 mlocs s bg cRole cCol label v lo hi enabled := by
        unfold umTcrSliderStateAt650
        exact congrArg (fun l => (⟨650, [], l, {}, { theme := tr0, nodeModDepthStack := [0] }⟩ : UmTcrState)) hlocEq
      rw [hMidEq] at hFastEq
      have hResMap : (Jvm.runJvmResFast umTcrSliderHooks 1600 LabeledSliderKt_LabeledSlider_1_prog 0
          LabeledSliderKt_LabeledSlider_1_prog
          (umTcrInitState (umTcrLabeledSliderSlots label v lo hi enabled) { theme := tr0 })).map
          (fun p => (p.1, p.2.heap.deferredCalls)) =
          some (.unit,
            [(171, [.str label, .ext .composer, .i32 4], tr0),
             (21, [.ext .composer, .i32 4], tr0)]) := by
        rw [hFastEq]; exact hMap
      cases hr : Jvm.runJvmResFast umTcrSliderHooks 1600 LabeledSliderKt_LabeledSlider_1_prog 0
          LabeledSliderKt_LabeledSlider_1_prog
          (umTcrInitState (umTcrLabeledSliderSlots label v lo hi enabled) { theme := tr0 }) with
      | none => simp [hr] at hResMap
      | some q =>
        rcases q with ⟨rv, endSt⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hResMap
        rcases hResMap with ⟨rfl, hd⟩
        exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hd⟩

private theorem umTcr_labeledSlider_stage1_true
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cRole : M3ColorRole) (cCol : UInt64)
    (label : String) (v lo hi : Float32) :
    let tr0 := umTcrTrackOnBg s bg cRole cCol
    ∃ endSt,
      Jvm.runJvmRes umTcrSliderHooks 1600 LabeledSliderKt_LabeledSlider_1_prog
        (umTcrInitState (umTcrLabeledSliderSlots label v lo hi true) { theme := tr0 }) =
        some (.unit, endSt) ∧
      endSt.heap.deferredCalls =
        [(171, [.str label, .ext .composer, .i32 4], tr0),
         (21, [.ext .composer, .i32 4], tr0)] :=
  umTcr_labeledSlider_stage1_of_phases s bg cRole cCol label v lo hi true
    (umTcr_labeledSlider_phase1_true s bg cRole cCol label v lo hi)
    (fun rest => umTcr_labeledSlider_phase2_true rest s bg cRole cCol label v lo hi)

private theorem umTcr_labeledSlider_stage1_false
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cRole : M3ColorRole) (cCol : UInt64)
    (label : String) (v lo hi : Float32) :
    let tr0 := umTcrTrackOnBg s bg cRole cCol
    ∃ endSt,
      Jvm.runJvmRes umTcrSliderHooks 1600 LabeledSliderKt_LabeledSlider_1_prog
        (umTcrInitState (umTcrLabeledSliderSlots label v lo hi false) { theme := tr0 }) =
        some (.unit, endSt) ∧
      endSt.heap.deferredCalls =
        [(171, [.str label, .ext .composer, .i32 4], tr0),
         (21, [.ext .composer, .i32 4], tr0)] :=
  umTcr_labeledSlider_stage1_of_phases s bg cRole cCol label v lo hi false
    (umTcr_labeledSlider_phase1_false s bg cRole cCol label v lo hi)
    (fun rest => umTcr_labeledSlider_phase2_false rest s bg cRole cCol label v lo hi)

private theorem umTcr_labeledSlider_lam4_drop51 :
    LabeledSliderKt_LabeledSlider_lambda_4_prog.drop 51 =
      .invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" umTcrTextDesc ::
      LabeledSliderKt_LabeledSlider_lambda_4_prog.drop 52 := rfl

private theorem umTcr_labeledSlider_lam4_phase1
    (tr0 : SoundThemeTrack) (label : String) :
    (Jvm.stepFastN umTcrBaseHooks 45 100 LabeledSliderKt_LabeledSlider_lambda_4_prog 0
        LabeledSliderKt_LabeledSlider_lambda_4_prog
        (umTcrInitState [(0, .str label), (1, .ext .composer), (2, .i32 4)] { theme := tr0 })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap)) =
    some (55, 51, LabeledSliderKt_LabeledSlider_lambda_4_prog.drop 51, 51,
      [.i32 262140, .i32 0, .i32 48, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
       .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0,
       .ext (.modifier []), .str label],
      {}, { theme := tr0 }) := by
  jvm_rfl

private theorem umTcr_labeledSlider_lam4_phase2
    (locs : Nat → UmTcrVal) (hp1 : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrBaseHooks 54 LabeledSliderKt_LabeledSlider_lambda_4_prog 52
        (LabeledSliderKt_LabeledSlider_lambda_4_prog.drop 52)
        ⟨52, [], locs, {}, hp1⟩).map (fun p => (p.1, p.2.heap)) =
      some (.ext .unitObj, hp1) := by
  jvm_rfl

private theorem umTcr_labeledSlider_stage2_label
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cRole : M3ColorRole) (cCol : UInt64)
    (label : String) :
    ∃ stLbl,
      Jvm.runJvmRes umTcrBaseHooks 100 LabeledSliderKt_LabeledSlider_lambda_4_prog
        (umTcrInitState [(0, .str label), (1, .ext .composer), (2, .i32 4)]
          { theme := umTcrTrackOnBg s bg cRole cCol }) =
        some (.ext .unitObj, stLbl) ∧
      stLbl.heap.theme.emittedTexts =
        [ { label := label, bg := bg, fgRole := some cRole, fgColor := cCol,
            enabled := true, ancestorOpaque := true, fontSizeSp := 14, isBold := false } ] := by
  let tr0 := umTcrTrackOnBg s bg cRole cCol
  let hp1 : UmTcrHeap := { theme := tr0.recordText label none none true 14 false }
  have h1 := umTcr_labeledSlider_lam4_phase1 tr0 label
  cases hs : Jvm.stepFastN umTcrBaseHooks 45 100 LabeledSliderKt_LabeledSlider_lambda_4_prog 0
      LabeledSliderKt_LabeledSlider_lambda_4_prog
      (umTcrInitState [(0, .str label), (1, .ext .composer), (2, .i32 4)] { theme := tr0 }) with
  | none => simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp⟩
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrBaseHooks 45 100
        LabeledSliderKt_LabeledSlider_lambda_4_prog 0 LabeledSliderKt_LabeledSlider_lambda_4_prog _ _ _ _ _ hs
      have hStep := Jvm.runJvmResFast_invokestatic_step umTcrBaseHooks (f := 54)
        (prog := LabeledSliderKt_LabeledSlider_lambda_4_prog) (pc := 51) (pc0 := 51)
        (rest := LabeledSliderKt_LabeledSlider_lambda_4_prog.drop 52)
        (umTcr_stepInvokeStatic_text {} 51 label (.ext (.modifier [])) [] 0
          .null (.i64 0) .null .null .null (.i64 0) .null .null (.i64 0)
          (.i32 0) (.i32 0) (.i32 0) (.i32 0) .null .null (.i32 48) (.i32 0) 262140
          [] mlocs {} { theme := tr0 } rfl rfl (by decide) (by decide))
      have hStep' :
          Jvm.runJvmResFast umTcrBaseHooks 55 LabeledSliderKt_LabeledSlider_lambda_4_prog 51
            (.invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" umTcrTextDesc ::
              LabeledSliderKt_LabeledSlider_lambda_4_prog.drop 52)
            ⟨51,
             [.i32 262140, .i32 0, .i32 48, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
              .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0,
              .ext (.modifier []), .str label],
             mlocs, {}, { theme := tr0 }⟩ =
          Jvm.runJvmResFast umTcrBaseHooks 54 LabeledSliderKt_LabeledSlider_lambda_4_prog 52
            (LabeledSliderKt_LabeledSlider_lambda_4_prog.drop 52)
            ⟨52, [], mlocs, {}, hp1⟩ := by
        simpa [umTcrApplyModOps, umTcrExitModOps, hp1] using hStep
      have hMap :
          (Jvm.runJvmResFast umTcrBaseHooks 100 LabeledSliderKt_LabeledSlider_lambda_4_prog 0
              LabeledSliderKt_LabeledSlider_lambda_4_prog
              (umTcrInitState [(0, .str label), (1, .ext .composer), (2, .i32 4)] { theme := tr0 })).map
            (fun p => (p.1, p.2.heap)) =
            some (.ext .unitObj, hp1) := by
        rw [hFast, hJh, hHp, umTcr_labeledSlider_lam4_drop51, hStep']
        exact umTcr_labeledSlider_lam4_phase2 mlocs hp1
      cases hr : Jvm.runJvmResFast umTcrBaseHooks 100 LabeledSliderKt_LabeledSlider_lambda_4_prog 0
          LabeledSliderKt_LabeledSlider_lambda_4_prog
          (umTcrInitState [(0, .str label), (1, .ext .composer), (2, .i32 4)] { theme := tr0 }) with
      | none => simp [hr] at hMap
      | some q =>
        rcases q with ⟨rv, stLbl⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨rfl, hh⟩
        exact ⟨stLbl, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr,
          by simp [hh, hp1, tr0, umTcrTrackOnBg, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame]⟩

private theorem umTcr_labeledSlider_stage3_overlay
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cRole : M3ColorRole) (cCol : UInt64) :
    ∃ stOv,
      Jvm.runJvmRes umTcrBaseHooks 80
        ComposableSingletons_LabeledSliderKt__get_lambda_1992538633__lambda_0_prog
        (umTcrInitState [(0, .ext .composer), (1, .i32 4)]
          { theme := umTcrTrackOnBg s bg cRole cCol }) =
        some (.ext .unitObj, stOv) ∧
      stOv.heap.theme.emittedTexts = [] := by
  jvm_prove

theorem umTcr_labeledSlider_crossPlatform_roleSound
    (s : M3ColorSchemeModel) (bgRole cRole : M3ColorRole)
    (hCompat : m3RoleCompatible bgRole cRole = true)
    (label : String) (v lo hi : Float32) (enabled : Bool) :
    ∃ stOuter trLbl trOv stLbl stOv,
      Jvm.runJvmRes umTcrSliderHooks 1600 LabeledSliderKt_LabeledSlider_1_prog
        (umTcrInitState (umTcrLabeledSliderSlots label v lo hi enabled)
          { theme := umTcrTrackOnRole s bgRole cRole }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls =
        [(171, [.str label, .ext .composer, .i32 4], trLbl),
         (21, [.ext .composer, .i32 4], trOv)] ∧
      Jvm.runJvmRes umTcrBaseHooks 100 LabeledSliderKt_LabeledSlider_lambda_4_prog
        (umTcrInitState [(0, .str label), (1, .ext .composer), (2, .i32 4)] { theme := trLbl }) =
        some (.ext .unitObj, stLbl) ∧
      Jvm.runJvmRes umTcrBaseHooks 80
        ComposableSingletons_LabeledSliderKt__get_lambda_1992538633__lambda_0_prog
        (umTcrInitState [(0, .ext .composer), (1, .i32 4)] { theme := trOv }) =
        some (.ext .unitObj, stOv) ∧
      stLbl.heap.theme.allTextsRoleSound = true ∧
      stOv.heap.theme.allTextsRoleSound = true := by
  cases enabled
  · rcases umTcr_labeledSlider_stage1_false s (.m3OpaqueRole bgRole (s.colorOfRole bgRole)) cRole (s.colorOfRole cRole) label v lo hi with ⟨stOuter, hr1, hd1⟩
    rcases umTcr_labeledSlider_stage2_label s (.m3OpaqueRole bgRole (s.colorOfRole bgRole)) cRole (s.colorOfRole cRole) label with ⟨stLbl, hr2, ht2⟩
    rcases umTcr_labeledSlider_stage3_overlay s (.m3OpaqueRole bgRole (s.colorOfRole bgRole)) cRole (s.colorOfRole cRole) with ⟨stOv, hr3, ht3⟩
    refine ⟨stOuter, _, _, stLbl, stOv, hr1, hd1, hr2, hr3, ?_, ?_⟩
    · simp [SoundThemeTrack.allTextsRoleSound, ht2, SoundEmittedText.roleSound, BgProvenance.role?, hCompat]
    · simp [SoundThemeTrack.allTextsRoleSound, ht3]
  · rcases umTcr_labeledSlider_stage1_true s (.m3OpaqueRole bgRole (s.colorOfRole bgRole)) cRole (s.colorOfRole cRole) label v lo hi with ⟨stOuter, hr1, hd1⟩
    rcases umTcr_labeledSlider_stage2_label s (.m3OpaqueRole bgRole (s.colorOfRole bgRole)) cRole (s.colorOfRole cRole) label with ⟨stLbl, hr2, ht2⟩
    rcases umTcr_labeledSlider_stage3_overlay s (.m3OpaqueRole bgRole (s.colorOfRole bgRole)) cRole (s.colorOfRole cRole) with ⟨stOv, hr3, ht3⟩
    refine ⟨stOuter, _, _, stLbl, stOv, hr1, hd1, hr2, hr3, ?_, ?_⟩
    · simp [SoundThemeTrack.allTextsRoleSound, ht2, SoundEmittedText.roleSound, BgProvenance.role?, hCompat]
    · simp [SoundThemeTrack.allTextsRoleSound, ht3]

theorem umTcr_labeledSlider_desktop_wcagAA
    (darkTheme : Bool) (label : String) (v lo hi : Float32) (enabled : Bool)
    (bgRole cRole : M3ColorRole) (hCompat : m3RoleCompatible bgRole cRole = true)
    (a : Nat) (ha : a ≤ 39) :
    let s := m3DefaultColorScheme darkTheme
    (∃ stOuter trLbl trOv stLbl stOv,
      Jvm.runJvmRes umTcrSliderHooks 1600 LabeledSliderKt_LabeledSlider_1_prog
        (umTcrInitState (umTcrLabeledSliderSlots label v lo hi enabled)
          { theme := umTcrTrackOnRole s bgRole cRole }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls =
        [(171, [.str label, .ext .composer, .i32 4], trLbl),
         (21, [.ext .composer, .i32 4], trOv)] ∧
      Jvm.runJvmRes umTcrBaseHooks 100 LabeledSliderKt_LabeledSlider_lambda_4_prog
        (umTcrInitState [(0, .str label), (1, .ext .composer), (2, .i32 4)] { theme := trLbl }) =
        some (.ext .unitObj, stLbl) ∧
      Jvm.runJvmRes umTcrBaseHooks 80
        ComposableSingletons_LabeledSliderKt__get_lambda_1992538633__lambda_0_prog
        (umTcrInitState [(0, .ext .composer), (1, .i32 4)] { theme := trOv }) =
        some (.ext .unitObj, stOv) ∧
      stLbl.heap.theme.allTextsRoleSound = true ∧
      stLbl.heap.theme.allTextsWcagAA = true ∧
      stOv.heap.theme.allTextsWcagAA = true) ∧
    (∃ stOuter trLbl trOv stLbl stOv,
      Jvm.runJvmRes umTcrSliderHooks 1600 LabeledSliderKt_LabeledSlider_1_prog
        (umTcrInitState (umTcrLabeledSliderSlots label v lo hi enabled)
          { theme := umTcrTrackOnTonalSurface s a }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls =
        [(171, [.str label, .ext .composer, .i32 4], trLbl),
         (21, [.ext .composer, .i32 4], trOv)] ∧
      Jvm.runJvmRes umTcrBaseHooks 100 LabeledSliderKt_LabeledSlider_lambda_4_prog
        (umTcrInitState [(0, .str label), (1, .ext .composer), (2, .i32 4)] { theme := trLbl }) =
        some (.ext .unitObj, stLbl) ∧
      Jvm.runJvmRes umTcrBaseHooks 80
        ComposableSingletons_LabeledSliderKt__get_lambda_1992538633__lambda_0_prog
        (umTcrInitState [(0, .ext .composer), (1, .i32 4)] { theme := trOv }) =
        some (.ext .unitObj, stOv) ∧
      stLbl.heap.theme.allTextsRoleSound = true ∧
      stLbl.heap.theme.allTextsWcagAA = true ∧
      stOv.heap.theme.allTextsWcagAA = true) := by
  intro s
  have hOk1 := umTcr_opaqueRole_roleSound_and_wcagAA darkTheme label bgRole cRole hCompat 14 false
  have hOk2 := umTcr_tonalSurface_roleSound_and_wcagAA darkTheme label a ha false 14 false
  rcases umTcr_labeledSlider_stage2_label s (.m3OpaqueRole bgRole (s.colorOfRole bgRole)) cRole (s.colorOfRole cRole) label with ⟨stL1, hrL1, htL1⟩
  rcases umTcr_labeledSlider_stage3_overlay s (.m3OpaqueRole bgRole (s.colorOfRole bgRole)) cRole (s.colorOfRole cRole) with ⟨stV1, hrV1, htV1⟩
  rcases umTcr_labeledSlider_stage2_label s (.m3TonalSurface s.surface s.surfaceTint a) .onSurface s.onSurface label with ⟨stL2, hrL2, htL2⟩
  rcases umTcr_labeledSlider_stage3_overlay s (.m3TonalSurface s.surface s.surfaceTint a) .onSurface s.onSurface with ⟨stV2, hrV2, htV2⟩
  cases enabled
  · rcases umTcr_labeledSlider_stage1_false s (.m3OpaqueRole bgRole (s.colorOfRole bgRole)) cRole (s.colorOfRole cRole) label v lo hi with ⟨stO1, hr1, hd1⟩
    rcases umTcr_labeledSlider_stage1_false s (.m3TonalSurface s.surface s.surfaceTint a) .onSurface s.onSurface label v lo hi with ⟨stO2, hr2, hd2⟩
    exact
      ⟨⟨stO1, _, _, stL1, stV1, hr1, hd1, hrL1, hrV1,
        by simpa [SoundThemeTrack.allTextsRoleSound, htL1, M3ColorSchemeModel.colorOfRole] using hOk1.1,
        by simpa [SoundThemeTrack.allTextsWcagAA, htL1, M3ColorSchemeModel.colorOfRole] using hOk1.2,
        by simp [SoundThemeTrack.allTextsWcagAA, htV1]⟩,
       ⟨stO2, _, _, stL2, stV2, hr2, hd2, hrL2, hrV2,
        by simpa [SoundThemeTrack.allTextsRoleSound, htL2, M3ColorSchemeModel.colorOfRole] using hOk2.1,
        by simpa [SoundThemeTrack.allTextsWcagAA, htL2, M3ColorSchemeModel.colorOfRole] using hOk2.2,
        by simp [SoundThemeTrack.allTextsWcagAA, htV2]⟩⟩
  · rcases umTcr_labeledSlider_stage1_true s (.m3OpaqueRole bgRole (s.colorOfRole bgRole)) cRole (s.colorOfRole cRole) label v lo hi with ⟨stO1, hr1, hd1⟩
    rcases umTcr_labeledSlider_stage1_true s (.m3TonalSurface s.surface s.surfaceTint a) .onSurface s.onSurface label v lo hi with ⟨stO2, hr2, hd2⟩
    exact
      ⟨⟨stO1, _, _, stL1, stV1, hr1, hd1, hrL1, hrV1,
        by simpa [SoundThemeTrack.allTextsRoleSound, htL1, M3ColorSchemeModel.colorOfRole] using hOk1.1,
        by simpa [SoundThemeTrack.allTextsWcagAA, htL1, M3ColorSchemeModel.colorOfRole] using hOk1.2,
        by simp [SoundThemeTrack.allTextsWcagAA, htV1]⟩,
       ⟨stO2, _, _, stL2, stV2, hr2, hd2, hrL2, hrV2,
        by simpa [SoundThemeTrack.allTextsRoleSound, htL2, M3ColorSchemeModel.colorOfRole] using hOk2.1,
        by simpa [SoundThemeTrack.allTextsWcagAA, htL2, M3ColorSchemeModel.colorOfRole] using hOk2.2,
        by simp [SoundThemeTrack.allTextsWcagAA, htV2]⟩⟩

/-! ### Section 3.4: `EditableSlider` Cross-Platform Role Soundness & Desktop Exact WCAG 2.1 AA

Covers ALL Material 3 `FilledTextFieldTokens` label & placeholder states on `surfaceContainerHighest`:
- Unfocused label & placeholder: `onSurfaceVariant` on `surfaceContainerHighest` (compatible M3 role pair;
  exact WCAG 2.1 AA in both Light and Dark default themes).
- Focused label (`FilledTextFieldTokens.getFocusLabelColor`): `primary` on `surfaceContainerHighest`
  (`4.97:1` Light, `7.20:1` Dark — passes exact WCAG 2.1 AA `≥ 4.5:1`, proven in
  `umTcr_primaryOnSurfaceContainerHighest_text_wcagAA`).
- Error label (`FilledTextFieldTokens.getErrorLabelColor`): `error` on `surfaceContainerHighest`
  (`5.04:1` Light, `7.18:1` Dark — passes exact WCAG 2.1 AA `≥ 4.5:1`, proven in
  `umTcr_errorOnSurfaceContainerHighest_text_wcagAA`). -/

private def umTcrEditableSliderLam3Slots (labelText placeholderText : String) (isError : Bool) :
    List (Nat × UmTcrVal) :=
  [(0, .ext (.editableSliderState placeholderText isError)),
   (1, .ext (.focusRequester 2)),
   (2, .null),
   (3, .null),
   (4, .null),
   (5, .ext .inputTransformation),
   (6, .ext (.focusRequester 1)),
   (7, .str labelText),
   (8, .ext .composer),
   (9, .i32 0)]

private theorem umTcr_editableSlider_drop187 :
    EditableSliderKt_EditableSlider_lambda_3_prog.drop 187 =
      .invokestatic "androidx/compose/material3/TextFieldKt" "TextField" umTcrTextFieldDesc ::
      EditableSliderKt_EditableSlider_lambda_3_prog.drop 188 := rfl

private theorem umTcr_editableSlider_phase1
    (s : M3ColorSchemeModel) (labelText placeholderText : String) (isError : Bool) :
    (Jvm.stepFastN umTcrLayer1Hooks 175 300 EditableSliderKt_EditableSlider_lambda_3_prog 0
        EditableSliderKt_EditableSlider_lambda_3_prog
        (umTcrInitState (umTcrEditableSliderLam3Slots labelText placeholderText isError)
          { theme := SoundThemeTrack.init s })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap)) =
    some (125, 187, EditableSliderKt_EditableSlider_lambda_3_prog.drop 187, 187,
      [.i32 33063740, .i32 0, .i32 114819072, .i32 14155776, .ext .composer,
       .null, .null, .null, .null, .null, .null,
       .ext .textFieldLineLimits,
       .ext (.lambdaVal
         "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$3$1$0:(Landroidx/compose/ui/focus/FocusRequester;Lkotlin/jvm/functions/Function0;)V"
         [.ext (.focusRequester 1)]),
       .heapRef 1, .null, .ext .inputTransformation,
       .i32 (if isError then 1 else 0),
       .null, .null, .null, .null, .null,
       .ext (.composableLambda
         "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$3$3:(Lcom/alexvanyo/composelife/ui/mobile/component/EditableSliderState;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
         [.ext (.editableSliderState placeholderText isError)]),
       .ext (.composableLambda
         "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$3$2:(Ljava/lang/String;Landroidx/compose/material3/TextFieldLabelScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
         [.str labelText]),
       .null, .null, .i32 0, .i32 0,
       .ext (.modifier []), .ext (.textFieldState placeholderText)],
      [], { theme := SoundThemeTrack.init s }) := by
  cases isError <;> jvm_rfl

private theorem umTcr_editableSlider_phase2
    (locs : Nat → UmTcrVal) (objs : Array (Jvm.HeapObj UmTcrExt)) (hp : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrLayer1Hooks 124 EditableSliderKt_EditableSlider_lambda_3_prog 188
        (EditableSliderKt_EditableSlider_lambda_3_prog.drop 188)
        ⟨188, [], locs, { objects := objs, statics := [] }, hp⟩).map (fun p => (p.1, p.2.heap)) =
      some (.ext .unitObj, hp) := by
  jvm_rfl

private theorem umTcr_editableSlider_lbl_drop49 :
    EditableSliderKt_EditableSlider_lambda_3_2_prog.drop 49 =
      .invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" umTcrTextDesc ::
      EditableSliderKt_EditableSlider_lambda_3_2_prog.drop 50 := rfl

private theorem umTcr_editableSlider_lbl_phase1
    (labelText : String) (objs : Array (Jvm.HeapObj UmTcrExt)) (hp0 : UmTcrHeap) :
    let jh0 : Jvm.JvmHeap UmTcrExt := { objects := objs, statics := [] }
    (Jvm.stepFastN umTcrBaseHooks 43 100 EditableSliderKt_EditableSlider_lambda_3_2_prog 0
        EditableSliderKt_EditableSlider_lambda_3_2_prog
        (umTcrInitState (umTcrArgsToSlots 0 [.str labelText, .ext .unitObj, .ext .composer, .i32 0]) hp0 jh0)).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap)) =
    some (57, 49, EditableSliderKt_EditableSlider_lambda_3_2_prog.drop 49, 49,
      [.i32 262142, .i32 0, .i32 0, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
       .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0, .null, .str labelText],
      jh0, hp0) := by
  intro jh0; jvm_rfl

private theorem umTcr_editableSlider_lbl_phase2
    (locs : Nat → UmTcrVal) (objs : Array (Jvm.HeapObj UmTcrExt)) (hp1 : UmTcrHeap) :
    let jh1 : Jvm.JvmHeap UmTcrExt := { objects := objs, statics := [] }
    (Jvm.runJvmResFast umTcrBaseHooks 56 EditableSliderKt_EditableSlider_lambda_3_2_prog 50
        (EditableSliderKt_EditableSlider_lambda_3_2_prog.drop 50)
        ⟨50, [], locs, jh1, hp1⟩).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
      some (.ext .unitObj, jh1, hp1) := by
  intro jh1; jvm_rfl

private theorem umTcr_editableSlider_lbl_eval
    (labelText : String) (objs : Array (Jvm.HeapObj UmTcrExt)) (hp0 : UmTcrHeap) :
    let jh0 : Jvm.JvmHeap UmTcrExt := { objects := objs, statics := [] }
    umTcrRunLeafComposable
      (.composableLambda
        "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$3$2:(Ljava/lang/String;Landroidx/compose/material3/TextFieldLabelScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
        [.str labelText])
      [.ext .composer, .i32 0] jh0 hp0 =
    some (jh0, { hp0 with theme := hp0.theme.recordText labelText none none hp0.currentEnabled 14 false }) := by
  intro jh0
  let hp1 : UmTcrHeap := { hp0 with theme := hp0.theme.recordText labelText none none hp0.currentEnabled 14 false }
  have h1 := umTcr_editableSlider_lbl_phase1 labelText objs hp0
  cases hs : Jvm.stepFastN umTcrBaseHooks 43 100 EditableSliderKt_EditableSlider_lambda_3_2_prog 0
      EditableSliderKt_EditableSlider_lambda_3_2_prog
      (umTcrInitState (umTcrArgsToSlots 0 [.str labelText, .ext .unitObj, .ext .composer, .i32 0]) hp0 jh0) with
  | none =>
    dsimp only [jh0] at hs h1
    simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      dsimp only [jh0] at hs h1
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp⟩
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrBaseHooks 43 100
        EditableSliderKt_EditableSlider_lambda_3_2_prog 0 EditableSliderKt_EditableSlider_lambda_3_2_prog _ _ _ _ _ hs
      have hStep := Jvm.runJvmResFast_invokestatic_step umTcrBaseHooks (f := 56)
        (prog := EditableSliderKt_EditableSlider_lambda_3_2_prog) (pc := 49) (pc0 := 49)
        (rest := EditableSliderKt_EditableSlider_lambda_3_2_prog.drop 50)
        (umTcr_stepInvokeStatic_text {} 49 labelText .null [] 0
          .null (.i64 0) .null .null .null (.i64 0) .null .null (.i64 0)
          (.i32 0) (.i32 0) (.i32 0) (.i32 0) .null .null (.i32 0) (.i32 0) 262142
          [] mlocs jh0 hp0 rfl rfl (by decide) (by decide))
      have hStep' :
          Jvm.runJvmResFast umTcrBaseHooks 57 EditableSliderKt_EditableSlider_lambda_3_2_prog 49
            (.invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" umTcrTextDesc ::
              EditableSliderKt_EditableSlider_lambda_3_2_prog.drop 50)
            ⟨49,
             [.i32 262142, .i32 0, .i32 0, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
              .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0, .null, .str labelText],
             mlocs, jh0, hp0⟩ =
          Jvm.runJvmResFast umTcrBaseHooks 56 EditableSliderKt_EditableSlider_lambda_3_2_prog 50
            (EditableSliderKt_EditableSlider_lambda_3_2_prog.drop 50)
            ⟨50, [], mlocs, jh0, hp1⟩ := by
        simpa [umTcrApplyModOps, umTcrExitModOps, hp1] using hStep
      have hMap :
          (Jvm.runJvmResFast umTcrBaseHooks 100 EditableSliderKt_EditableSlider_lambda_3_2_prog 0
              EditableSliderKt_EditableSlider_lambda_3_2_prog
              (umTcrInitState (umTcrArgsToSlots 0 [.str labelText, .ext .unitObj, .ext .composer, .i32 0]) hp0 jh0)).map
            (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
            some (.ext .unitObj, jh0, hp1) := by
        rw [hFast, hJh, hHp, umTcr_editableSlider_lbl_drop49, hStep']
        exact umTcr_editableSlider_lbl_phase2 mlocs objs hp1
      have hSz :
          ("REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$3$2:(Ljava/lang/String;Landroidx/compose/material3/TextFieldLabelScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;").utf8ByteSize = 223 := by
        jvm_rfl
      rw [umTcrRunLeafComposable_size223 _ hSz]
      exact umTcrEvalVoid_of_map hMap

private theorem umTcr_editableSlider_ph_drop47 :
    EditableSliderKt_EditableSlider_lambda_3_3_prog.drop 47 =
      .invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" umTcrTextDesc ::
      EditableSliderKt_EditableSlider_lambda_3_3_prog.drop 48 := rfl

private theorem umTcr_editableSlider_ph_phase1
    (placeholderText : String) (isError : Bool) (objs : Array (Jvm.HeapObj UmTcrExt)) (hp0 : UmTcrHeap) :
    let jh0 : Jvm.JvmHeap UmTcrExt := { objects := objs, statics := [] }
    (Jvm.stepFastN umTcrBaseHooks 41 100 EditableSliderKt_EditableSlider_lambda_3_3_prog 0
        EditableSliderKt_EditableSlider_lambda_3_3_prog
        (umTcrInitState
          (umTcrArgsToSlots 0 [.ext (.editableSliderState placeholderText isError), .ext .composer, .i32 0])
          hp0 jh0)).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap)) =
    some (59, 47, EditableSliderKt_EditableSlider_lambda_3_3_prog.drop 47, 47,
      [.i32 262142, .i32 0, .i32 0, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
       .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0, .null, .str placeholderText],
      jh0, hp0) := by
  intro jh0; jvm_rfl

private theorem umTcr_editableSlider_ph_phase2
    (locs : Nat → UmTcrVal) (objs : Array (Jvm.HeapObj UmTcrExt)) (hp1 : UmTcrHeap) :
    let jh1 : Jvm.JvmHeap UmTcrExt := { objects := objs, statics := [] }
    (Jvm.runJvmResFast umTcrBaseHooks 58 EditableSliderKt_EditableSlider_lambda_3_3_prog 48
        (EditableSliderKt_EditableSlider_lambda_3_3_prog.drop 48)
        ⟨48, [], locs, jh1, hp1⟩).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
      some (.ext .unitObj, jh1, hp1) := by
  intro jh1; jvm_rfl

private theorem umTcr_editableSlider_ph_eval
    (placeholderText : String) (isError : Bool) (objs : Array (Jvm.HeapObj UmTcrExt)) (hp0 : UmTcrHeap) :
    let jh0 : Jvm.JvmHeap UmTcrExt := { objects := objs, statics := [] }
    umTcrRunLeafComposable
      (.composableLambda
        "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$3$3:(Lcom/alexvanyo/composelife/ui/mobile/component/EditableSliderState;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
        [.ext (.editableSliderState placeholderText isError)])
      [.ext .composer, .i32 0] jh0 hp0 =
    some (jh0, { hp0 with theme := hp0.theme.recordText placeholderText none none hp0.currentEnabled 14 false }) := by
  intro jh0
  let hp1 : UmTcrHeap := { hp0 with theme := hp0.theme.recordText placeholderText none none hp0.currentEnabled 14 false }
  have h1 := umTcr_editableSlider_ph_phase1 placeholderText isError objs hp0
  cases hs : Jvm.stepFastN umTcrBaseHooks 41 100 EditableSliderKt_EditableSlider_lambda_3_3_prog 0
      EditableSliderKt_EditableSlider_lambda_3_3_prog
      (umTcrInitState
        (umTcrArgsToSlots 0 [.ext (.editableSliderState placeholderText isError), .ext .composer, .i32 0])
        hp0 jh0) with
  | none =>
    dsimp only [jh0] at hs h1
    simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      dsimp only [jh0] at hs h1
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp⟩
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrBaseHooks 41 100
        EditableSliderKt_EditableSlider_lambda_3_3_prog 0 EditableSliderKt_EditableSlider_lambda_3_3_prog _ _ _ _ _ hs
      have hStep := Jvm.runJvmResFast_invokestatic_step umTcrBaseHooks (f := 58)
        (prog := EditableSliderKt_EditableSlider_lambda_3_3_prog) (pc := 47) (pc0 := 47)
        (rest := EditableSliderKt_EditableSlider_lambda_3_3_prog.drop 48)
        (umTcr_stepInvokeStatic_text {} 47 placeholderText .null [] 0
          .null (.i64 0) .null .null .null (.i64 0) .null .null (.i64 0)
          (.i32 0) (.i32 0) (.i32 0) (.i32 0) .null .null (.i32 0) (.i32 0) 262142
          [] mlocs jh0 hp0 rfl rfl (by decide) (by decide))
      have hStep' :
          Jvm.runJvmResFast umTcrBaseHooks 59 EditableSliderKt_EditableSlider_lambda_3_3_prog 47
            (.invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" umTcrTextDesc ::
              EditableSliderKt_EditableSlider_lambda_3_3_prog.drop 48)
            ⟨47,
             [.i32 262142, .i32 0, .i32 0, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
              .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0, .null, .str placeholderText],
             mlocs, jh0, hp0⟩ =
          Jvm.runJvmResFast umTcrBaseHooks 58 EditableSliderKt_EditableSlider_lambda_3_3_prog 48
            (EditableSliderKt_EditableSlider_lambda_3_3_prog.drop 48)
            ⟨48, [], mlocs, jh0, hp1⟩ := by
        simpa [umTcrApplyModOps, umTcrExitModOps, hp1] using hStep
      have hMap :
          (Jvm.runJvmResFast umTcrBaseHooks 100 EditableSliderKt_EditableSlider_lambda_3_3_prog 0
              EditableSliderKt_EditableSlider_lambda_3_3_prog
              (umTcrInitState
                (umTcrArgsToSlots 0 [.ext (.editableSliderState placeholderText isError), .ext .composer, .i32 0])
                hp0 jh0)).map
            (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
            some (.ext .unitObj, jh0, hp1) := by
        rw [hFast, hJh, hHp, umTcr_editableSlider_ph_drop47, hStep']
        exact umTcr_editableSlider_ph_phase2 mlocs objs hp1
      have hSz :
          ("REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$3$3:(Lcom/alexvanyo/composelife/ui/mobile/component/EditableSliderState;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;").utf8ByteSize = 224 := by
        jvm_rfl
      rw [umTcrRunLeafComposable_size224 _ hSz]
      exact umTcrEvalVoid_of_map hMap

private theorem umTcr_editableSlider_exec
    (s : M3ColorSchemeModel) (labelText placeholderText : String) (isError : Bool) :
    ∃ endSt,
      Jvm.runJvmRes umTcrLayer1Hooks 300 EditableSliderKt_EditableSlider_lambda_3_prog
        (umTcrInitState (umTcrEditableSliderLam3Slots labelText placeholderText isError)
          { theme := SoundThemeTrack.init s }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.theme.emittedTexts =
        [ { label := labelText
            bg := if (composeColorToRgba s.surfaceContainerHighest).a == 255 then
                    .m3OpaqueRole .surfaceContainerHighest s.surfaceContainerHighest
                  else .unverifiedManualBackground "translucent Surface color"
            fgRole := some (if isError then .error else .onSurfaceVariant)
            fgColor := if isError then s.error else s.onSurfaceVariant
            enabled := true
            ancestorOpaque := true
            fontSizeSp := 14
            isBold := false },
          { label := placeholderText
            bg := if (composeColorToRgba s.surfaceContainerHighest).a == 255 then
                    .m3OpaqueRole .surfaceContainerHighest s.surfaceContainerHighest
                  else .unverifiedManualBackground "translucent Surface color"
            fgRole := some .onSurfaceVariant
            fgColor := s.onSurfaceVariant
            enabled := true
            ancestorOpaque := true
            fontSizeSp := 14
            isBold := false } ] := by
  have h1 := umTcr_editableSlider_phase1 s labelText placeholderText isError
  cases hs : Jvm.stepFastN umTcrLayer1Hooks 175 300 EditableSliderKt_EditableSlider_lambda_3_prog 0
      EditableSliderKt_EditableSlider_lambda_3_prog
      (umTcrInitState (umTcrEditableSliderLam3Slots labelText placeholderText isError)
        { theme := SoundThemeTrack.init s }) with
  | none => simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      cases mjh with
      | mk mObjs mStatics =>
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hFast := Jvm.runJvmResFast_of_stepFastN umTcrLayer1Hooks 175 300
          EditableSliderKt_EditableSlider_lambda_3_prog 0 EditableSliderKt_EditableSlider_lambda_3_prog _ _ _ _ _ hs
        let lblRole : M3ColorRole := if isError then .error else .onSurfaceVariant
        let trLbl := (SoundThemeTrack.init s).enterOpaqueSurface .surfaceContainerHighest (some lblRole)
        let hpLbl1 : UmTcrHeap :=
          { theme := trLbl.recordText labelText none none true 14 false, currentEnabled := true }
        let trPh := hpLbl1.theme.exitFrame.enterOpaqueSurface .surfaceContainerHighest (some .onSurfaceVariant)
        let hpPh1 : UmTcrHeap :=
          { theme := trPh.recordText placeholderText none none true 14 false, currentEnabled := true }
        let lblLam : UmTcrExt := .composableLambda
          "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$3$2:(Ljava/lang/String;Landroidx/compose/material3/TextFieldLabelScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
          [.str labelText]
        let phLam : UmTcrExt := .composableLambda
          "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$3$3:(Lcom/alexvanyo/composelife/ui/mobile/component/EditableSliderState;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
          [.ext (.editableSliderState placeholderText isError)]
        have hLblRun := umTcr_editableSlider_lbl_eval labelText mObjs { theme := trLbl, currentEnabled := true }
        have hPhRun := umTcr_editableSlider_ph_eval placeholderText isError mObjs { hpLbl1 with theme := trPh, currentEnabled := true }
        have hM1 : ((33063740 : UInt32) &&& 4194304 != 0) = true := by decide
        have hM2 : ((33063740 : UInt32) &&& 16 != 0) = true := by decide
        have hM3 : ((33063740 : UInt32) &&& 4 != 0) = true := by decide
        have hM4 : ((33063740 : UInt32) &&& 8192 != 0) = false := by decide
        have hStep187 := Jvm.runJvmResFast_invokestatic_step umTcrLayer1Hooks (f := 124)
          (prog := EditableSliderKt_EditableSlider_lambda_3_prog) (pc := 187) (pc0 := 187)
          (rest := EditableSliderKt_EditableSlider_lambda_3_prog.drop 188)
          (umTcr_stepInvokeStatic_textField umTcrLayer1Disp 187
            (.ext (.textFieldState placeholderText)) (.i32 0) .null .null .null .null .null .null .null
            (.ext .inputTransformation) .null (.heapRef 1)
            (.ext (.lambdaVal
              "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$3$1$0:(Landroidx/compose/ui/focus/FocusRequester;Lkotlin/jvm/functions/Function0;)V"
              [.ext (.focusRequester 1)]))
            (.ext .textFieldLineLimits) .null .null .null .null .null .null
            (.i32 14155776) (.i32 114819072) (.i32 0)
            [] 0 (if isError then 1 else 0) 33063740 lblLam phLam [] mlocs
            { objects := mObjs, statics := [] } { objects := mObjs, statics := [] } { objects := mObjs, statics := [] }
            { theme := SoundThemeTrack.init s } hpLbl1 hpPh1 rfl
            (by cases isError <;> simpa [umTcrLayer1Disp, umTcrApplyModOps, trLbl, lblRole, lblLam, hpLbl1, hM1, hM2, hM3, hM4] using hLblRun)
            (by simpa [umTcrLayer1Disp, trPh, phLam, hpLbl1, hpPh1, hM1, hM2, hM3] using hPhRun))
        have hMap :
            (Jvm.runJvmResFast umTcrLayer1Hooks 300 EditableSliderKt_EditableSlider_lambda_3_prog 0
                EditableSliderKt_EditableSlider_lambda_3_prog
                (umTcrInitState (umTcrEditableSliderLam3Slots labelText placeholderText isError)
                  { theme := SoundThemeTrack.init s })).map (fun p => (p.1, p.2.heap)) =
              some (.ext .unitObj, { hpPh1 with theme := umTcrExitModOps hpPh1.theme.exitFrame 0, currentEnabled := true }) := by
          rw [hFast, umTcr_editableSlider_drop187, hStep187]
          exact umTcr_editableSlider_phase2 mlocs mObjs _
        cases hr : Jvm.runJvmResFast umTcrLayer1Hooks 300 EditableSliderKt_EditableSlider_lambda_3_prog 0
            EditableSliderKt_EditableSlider_lambda_3_prog
            (umTcrInitState (umTcrEditableSliderLam3Slots labelText placeholderText isError)
              { theme := SoundThemeTrack.init s }) with
        | none => simp [hr] at hMap
        | some q =>
          rcases q with ⟨rv, endSt⟩
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
          rcases hMap with ⟨rfl, hh⟩
          refine ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, ?_⟩
          rw [hh]
          cases isError <;>
            simp [hpPh1, trPh, hpLbl1, trLbl, lblRole, umTcrExitModOps, SoundThemeTrack.init,
              SoundThemeTrack.enterOpaqueSurface, SoundThemeTrack.recordText, SoundThemeTrack.exitFrame,
              SoundThemeTrack.currentFrame, M3ColorSchemeModel.colorOfRole]

theorem umTcr_editableSlider_crossPlatform_roleSound
    (s : M3ColorSchemeModel)
    (hSchOpaque : (composeColorToRgba s.surfaceContainerHighest).a = 255)
    (labelText placeholderText : String) :
    ∃ endSt,
      Jvm.runJvmRes umTcrLayer1Hooks 300 EditableSliderKt_EditableSlider_lambda_3_prog
        (umTcrInitState (umTcrEditableSliderLam3Slots labelText placeholderText false)
          { theme := SoundThemeTrack.init s }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.theme.allTextsRoleSound = true := by
  rcases umTcr_editableSlider_exec s labelText placeholderText false with ⟨endSt, hRun, hTexts⟩
  refine ⟨endSt, hRun, ?_⟩
  simp [SoundThemeTrack.allTextsRoleSound, hTexts, SoundEmittedText.roleSound,
    BgProvenance.role?, hSchOpaque, m3RoleCompatible, isM3SurfaceRole]

theorem umTcr_editableSlider_desktop_wcagAA
    (darkTheme : Bool) (labelText placeholderText : String) (isError : Bool) :
    let s := m3DefaultColorScheme darkTheme
    ∃ endSt,
      Jvm.runJvmRes umTcrLayer1Hooks 300 EditableSliderKt_EditableSlider_lambda_3_prog
        (umTcrInitState (umTcrEditableSliderLam3Slots labelText placeholderText isError)
          { theme := SoundThemeTrack.init s }) =
        some (.ext .unitObj, endSt) ∧
      (isError = false → endSt.heap.theme.allTextsRoleSound = true) ∧
      endSt.heap.theme.allTextsWcagAA = true ∧
      -- Focused label state (`FilledTextFieldTokens.getFocusLabelColor`: `primary` on
      -- `surfaceContainerHighest`, 4.97:1 Light / 7.20:1 Dark) also meets exact WCAG 2.1 AA.
      SoundEmittedText.wcagAA
        { label := labelText
          bg := .m3OpaqueRole .surfaceContainerHighest s.surfaceContainerHighest
          fgRole := some .primary
          fgColor := s.primary
          enabled := true
          ancestorOpaque := true
          fontSizeSp := 14
          isBold := false } = true := by
  intro s
  rcases umTcr_editableSlider_exec s labelText placeholderText isError with ⟨endSt, hRun, hTexts⟩
  have hSchOp : (composeColorToRgba s.surfaceContainerHighest).a = 255 :=
    umTcr_m3Default_role_opaque darkTheme .surfaceContainerHighest
  have hOsv := umTcr_opaqueRole_roleSound_and_wcagAA darkTheme placeholderText
    .surfaceContainerHighest .onSurfaceVariant rfl 14 false
  have hOsvLbl := umTcr_opaqueRole_roleSound_and_wcagAA darkTheme labelText
    .surfaceContainerHighest .onSurfaceVariant rfl 14 false
  have hErrWcag := umTcr_errorOnSurfaceContainerHighest_text_wcagAA darkTheme labelText
  have hFocusWcag := umTcr_primaryOnSurfaceContainerHighest_text_wcagAA darkTheme labelText
  refine ⟨endSt, hRun, ?_, ?_, hFocusWcag⟩
  · intro hNoErr
    subst hNoErr
    simp only [SoundThemeTrack.allTextsRoleSound, hTexts, hSchOp, beq_self_eq_true, ↓reduceIte,
      Bool.false_eq_true, List.all_cons, List.all_nil, Bool.and_true]
    exact Bool.and_eq_true_iff.mpr ⟨hOsvLbl.1, hOsv.1⟩
  · cases isError
    · simp only [SoundThemeTrack.allTextsWcagAA, hTexts, hSchOp, beq_self_eq_true, ↓reduceIte,
        Bool.false_eq_true, List.all_cons, List.all_nil, Bool.and_true]
      exact Bool.and_eq_true_iff.mpr ⟨hOsvLbl.2, hOsv.2⟩
    · simp only [SoundThemeTrack.allTextsWcagAA, hTexts, hSchOp, beq_self_eq_true, ↓reduceIte,
        List.all_cons, List.all_nil, Bool.and_true]
      exact Bool.and_eq_true_iff.mpr ⟨hErrWcag, hOsv.2⟩

/-! ### Section 3.5: `TextFieldDropdown` Cross-Platform Role Soundness & Desktop Exact WCAG 2.1 AA
    (Chained Real Bytecode: `TextFieldDropdown` -> `lambda$4$4` (`DropdownMenu`) ->
     `lambda$4$4$0$1` (`forEach DropdownMenuItem`) -> `lambda$4$4$0$1$0$0` (`Text`)) -/

private def umTcrDropdownSlots (label : String) (cur o1 o2 : UmTcrDropdownOption) :
    List (Nat × UmTcrVal) :=
  [(0, .str label),
   (1, .ext (.dropdownOption cur)),
   (2, .ext (.optionList [o1, o2])),
   (3, .ext (.lambdaVal "setValue" [])),
   (4, .ext (.modifier [])),
   (5, .ext .composer),
   (6, .i32 0),
   (7, .i32 0)]

private def umTcrDropdownLabelTrack (s : M3ColorSchemeModel) (bg : BgProvenance) : SoundThemeTrack :=
  let tr0 := umTcrTrackOnBg s bg .onSurface s.onSurface
  let cur := tr0.currentFrame
  { tr0 with frames := { cur with contentRole := .onSurfaceVariant, contentColor := s.onSurfaceVariant } :: tr0.frames }

private theorem umTcr_tfd_drop546 :
    TextFieldDropdownKt_TextFieldDropdown_prog.drop 546 =
      .invokevirtual "androidx/compose/material3/OutlinedTextFieldDefaults" "decorator" umTcrDecoratorDesc ::
      TextFieldDropdownKt_TextFieldDropdown_prog.drop 547 := rfl

private def umTcrTfdTailLocals (label : String) (cur o1 o2 : UmTcrDropdownOption) : List (Nat × UmTcrVal) :=
  [(0, .str label), (1, .ext (.dropdownOption cur)), (2, .ext (.optionList [o1, o2])),
   (3, .ext (.lambdaVal "setValue" [])), (4, .ext (.modifier [])), (5, .ext .composer),
   (6, .i32 0), (7, .i32 0),
   (13, .ext .composer), (19, .ext .composer), (26, .ext .composer),
   (32, .ext .composer), (35, .ext .composer), (44, .str cur.displayText)]

private theorem umTcr_tfd_stage1_phase1
    (s : M3ColorSchemeModel) (bg : BgProvenance)
    (label : String) (cur o1 o2 : UmTcrDropdownOption) :
    let tr0 := umTcrTrackOnBg s bg .onSurface s.onSurface
    (Jvm.stepFastN umTcrLayer1Hooks 510 1200 TextFieldDropdownKt_TextFieldDropdown_prog 0
        TextFieldDropdownKt_TextFieldDropdown_prog
        (umTcrInitState (umTcrDropdownSlots label cur o1 o2)
          { theme := tr0, dropdownExpanded := true })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap,
                 (umTcrTfdTailLocals label cur o1 o2).map (fun q => p.2.2.2.locals q.1))) =
    some (690, 546, TextFieldDropdownKt_TextFieldDropdown_prog.drop 546, 546,
      [.i32 64672, .i32 14155776, .i32 806907312, .ext .composer,
       .ext (.composableLambda
         "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4:(Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/runtime/MutableState;Lkotlinx/collections/immutable/ImmutableList;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
         [.ext .interactionSource, .ext .mutableExpanded, .ext (.optionList [o1, o2]), .ext (.lambdaVal "setValue" [])]),
       .null, .null, .i32 0, .null, .null, .null,
       .ext (.composableLambda
         "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$3:(Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
         [.ext .mutableExpanded]),
       .null, .null,
       .ext (.composableLambda
         "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$2:(Ljava/lang/String;Landroidx/compose/material3/TextFieldLabelScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
         [.str label]),
       .null, .ext .interactionSource, .null, .ext .textFieldLineLimits,
       .i32 1, .heapRef 0, .ext .outlinedTextFieldDefaults],
      [], { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] },
      (umTcrTfdTailLocals label cur o1 o2).map Prod.snd) := by
  intro tr0; jvm_rfl

private theorem umTcr_tfd_stage1_phase2
    (s : M3ColorSchemeModel) (bg : BgProvenance)
    (label : String) (cur o1 o2 : UmTcrDropdownOption)
    (rest : Nat → UmTcrVal) (objs : Array (Jvm.HeapObj UmTcrExt)) :
    let tr0 := umTcrTrackOnBg s bg .onSurface s.onSurface
    let lblLam := UmTcrExt.composableLambda
      "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$2:(Ljava/lang/String;Landroidx/compose/material3/TextFieldLabelScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
      [.str label]
    let contLam := UmTcrExt.composableLambda
      "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4:(Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/runtime/MutableState;Lkotlinx/collections/immutable/ImmutableList;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
      [.ext .interactionSource, .ext .mutableExpanded, .ext (.optionList [o1, o2]), .ext (.lambdaVal "setValue" [])]
    (Jvm.runJvmResFast umTcrLayer1Hooks 689 TextFieldDropdownKt_TextFieldDropdown_prog 547
        (TextFieldDropdownKt_TextFieldDropdown_prog.drop 547)
        ⟨547, [.ext (.textFieldDecorator lblLam contLam true false true)],
         umTcrOverrideLocals (umTcrTfdTailLocals label cur o1 o2) rest,
         { objects := objs, statics := [] },
         { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] }⟩).map
      (fun p => (p.1, p.2.heap.deferredCalls)) =
    some (.unit,
      [(229, [.str label, .ext .composer, .i32 0], umTcrDropdownLabelTrack s bg),
       (345,
        [.ext .interactionSource, .ext .mutableExpanded, .ext (.optionList [o1, o2]),
         .ext (.lambdaVal "setValue" []), .ext .composer, .i32 0], tr0),
       (181, [.str cur.displayText, .ext .composer, .i32 0], tr0)]) := by
  intro tr0 lblLam contLam; jvm_rfl

private theorem umTcr_tfd_stage1_outer
    (s : M3ColorSchemeModel) (bg : BgProvenance)
    (label : String) (cur o1 o2 : UmTcrDropdownOption) :
    let tr0 := umTcrTrackOnBg s bg .onSurface s.onSurface
    ∃ stOuter,
      Jvm.runJvmRes umTcrLayer1Hooks 1200 TextFieldDropdownKt_TextFieldDropdown_prog
        (umTcrInitState (umTcrDropdownSlots label cur o1 o2)
          { theme := tr0, dropdownExpanded := true }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls =
        [(229, [.str label, .ext .composer, .i32 0], umTcrDropdownLabelTrack s bg),
         (345,
          [.ext .interactionSource, .ext .mutableExpanded, .ext (.optionList [o1, o2]),
           .ext (.lambdaVal "setValue" []), .ext .composer, .i32 0], tr0),
         (181, [.str cur.displayText, .ext .composer, .i32 0], tr0)] := by
  intro tr0
  have h1 := umTcr_tfd_stage1_phase1 s bg label cur o1 o2
  cases hs : Jvm.stepFastN umTcrLayer1Hooks 510 1200 TextFieldDropdownKt_TextFieldDropdown_prog 0
      TextFieldDropdownKt_TextFieldDropdown_prog
      (umTcrInitState (umTcrDropdownSlots label cur o1 o2)
        { theme := tr0, dropdownExpanded := true }) with
  | none =>
    dsimp only [tr0] at hs
    simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      cases mjh with
      | mk mObjs mStatics =>
        dsimp only [tr0] at hs
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLocs⟩
        have hLocEq : mlocs = umTcrOverrideLocals (umTcrTfdTailLocals label cur o1 o2) mlocs :=
          umTcr_eq_overrideLocals _ mlocs hLocs
        have hFast := Jvm.runJvmResFast_of_stepFastN umTcrLayer1Hooks 510 1200
          TextFieldDropdownKt_TextFieldDropdown_prog 0 TextFieldDropdownKt_TextFieldDropdown_prog _ _ _ _ _ hs
        let lblLam := UmTcrExt.composableLambda
          "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$2:(Ljava/lang/String;Landroidx/compose/material3/TextFieldLabelScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
          [.str label]
        let contLam := UmTcrExt.composableLambda
          "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4:(Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/runtime/MutableState;Lkotlinx/collections/immutable/ImmutableList;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
          [.ext .interactionSource, .ext .mutableExpanded, .ext (.optionList [o1, o2]), .ext (.lambdaVal "setValue" [])]
        let trLam := UmTcrExt.composableLambda
          "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$3:(Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
          [.ext .mutableExpanded]
        have hStep546 := Jvm.runJvmResFast_invokevirtual_step umTcrLayer1Hooks (f := 689)
          (prog := TextFieldDropdownKt_TextFieldDropdown_prog) (pc := 546) (pc0 := 546)
          (rest := TextFieldDropdownKt_TextFieldDropdown_prog.drop 547)
          (umTcr_stepInvokeVirtual_decorator _ 546 (.heapRef 0) (.ext .textFieldLineLimits) .null
            (.ext .interactionSource) .null .null .null (.ext trLam) .null .null .null .null .null
            (.i32 806907312) (.i32 14155776) 1 0 64672 lblLam contLam [] mlocs
            { objects := mObjs, statics := [] }
            { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] } rfl)
        have hMap :
            (Jvm.runJvmResFast umTcrLayer1Hooks 1200 TextFieldDropdownKt_TextFieldDropdown_prog 0
                TextFieldDropdownKt_TextFieldDropdown_prog
                (umTcrInitState (umTcrDropdownSlots label cur o1 o2)
                  { theme := tr0, dropdownExpanded := true })).map (fun p => (p.1, p.2.heap.deferredCalls)) =
              some (.unit,
                [(229, [.str label, .ext .composer, .i32 0], umTcrDropdownLabelTrack s bg),
                 (345,
                  [.ext .interactionSource, .ext .mutableExpanded, .ext (.optionList [o1, o2]),
                   .ext (.lambdaVal "setValue" []), .ext .composer, .i32 0], tr0),
                 (181, [.str cur.displayText, .ext .composer, .i32 0], tr0)]) := by
          rw [hFast, umTcr_tfd_drop546, hStep546]
          have hStEq :
              (⟨547,
                [.ext (.textFieldDecorator lblLam contLam ((1 : UInt32) != 0)
                  (if ((64672 : UInt32) &&& 8192) != 0 then false else ((0 : UInt32) != 0))
                  (((64672 : UInt32) &&& 16384) != 0))],
                mlocs, { objects := mObjs, statics := [] },
                { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] }⟩ : UmTcrState) =
              ⟨547,
               [.ext (.textFieldDecorator lblLam contLam true false true)],
               umTcrOverrideLocals (umTcrTfdTailLocals label cur o1 o2) mlocs,
               { objects := mObjs, statics := [] },
               { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] }⟩ :=
            congrArg (fun l => (⟨547, [.ext (.textFieldDecorator lblLam contLam true false true)], l,
              { objects := mObjs, statics := [] },
              { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] }⟩ : UmTcrState)) hLocEq
          rw [hStEq]
          exact umTcr_tfd_stage1_phase2 s bg label cur o1 o2 mlocs mObjs
        cases hr : Jvm.runJvmResFast umTcrLayer1Hooks 1200 TextFieldDropdownKt_TextFieldDropdown_prog 0
            TextFieldDropdownKt_TextFieldDropdown_prog
            (umTcrInitState (umTcrDropdownSlots label cur o1 o2)
              { theme := tr0, dropdownExpanded := true }) with
        | none => simp [hr] at hMap
        | some q =>
          rcases q with ⟨rv, stOuter⟩
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
          rcases hMap with ⟨rfl, hd⟩
          exact ⟨stOuter, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hd⟩

private theorem umTcr_tfd_lam42_drop49 :
    TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog.drop 49 =
      .invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" umTcrTextDesc ::
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog.drop 50 := rfl

private theorem umTcr_tfd_lam42_phase1 (tr0 : SoundThemeTrack) (label : String) :
    (Jvm.stepFastN umTcrBaseHooks 43 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog 0
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog
        (umTcrInitState [(0, .str label), (1, .ext .unitObj), (2, .ext .composer), (3, .i32 0)]
          { theme := tr0 })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap)) =
    some (57, 49, TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog.drop 49, 49,
      [.i32 262142, .i32 0, .i32 0, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
       .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0, .null, .str label],
      {}, { theme := tr0 }) := by
  jvm_rfl

private theorem umTcr_tfd_lam42_phase2 (locs : Nat → UmTcrVal) (hp1 : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrBaseHooks 56 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog 50
        (TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog.drop 50)
        ⟨50, [], locs, {}, hp1⟩).map (fun p => (p.1, p.2.heap)) =
      some (.ext .unitObj, hp1) := by
  jvm_rfl

private theorem umTcr_tfd_stage2_label
    (s : M3ColorSchemeModel) (bg : BgProvenance) (label : String) :
    ∃ stLbl,
      Jvm.runJvmRes umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog
        (umTcrInitState [(0, .str label), (1, .ext .unitObj), (2, .ext .composer), (3, .i32 0)]
          { theme := umTcrDropdownLabelTrack s bg }) =
        some (.ext .unitObj, stLbl) ∧
      stLbl.heap.theme.emittedTexts =
        [ { label := label, bg := bg, fgRole := some .onSurfaceVariant, fgColor := s.onSurfaceVariant,
            enabled := true, ancestorOpaque := true, fontSizeSp := 14, isBold := false } ] := by
  let tr0 := umTcrDropdownLabelTrack s bg
  let hp1 : UmTcrHeap := { theme := tr0.recordText label none none true 14 false }
  have h1 := umTcr_tfd_lam42_phase1 tr0 label
  cases hs : Jvm.stepFastN umTcrBaseHooks 43 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog 0
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog
      (umTcrInitState [(0, .str label), (1, .ext .unitObj), (2, .ext .composer), (3, .i32 0)] { theme := tr0 }) with
  | none => simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp⟩
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrBaseHooks 43 100
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog 0 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog _ _ _ _ _ hs
      have hStep := Jvm.runJvmResFast_invokestatic_step umTcrBaseHooks (f := 56)
        (prog := TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog) (pc := 49) (pc0 := 49)
        (rest := TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog.drop 50)
        (umTcr_stepInvokeStatic_text {} 49 label .null [] 0
          .null (.i64 0) .null .null .null (.i64 0) .null .null (.i64 0)
          (.i32 0) (.i32 0) (.i32 0) (.i32 0) .null .null (.i32 0) (.i32 0) 262142
          [] mlocs {} { theme := tr0 } rfl rfl (by decide) (by decide))
      have hStep' :
          Jvm.runJvmResFast umTcrBaseHooks 57 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog 49
            (.invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" umTcrTextDesc ::
              TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog.drop 50)
            ⟨49,
             [.i32 262142, .i32 0, .i32 0, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
              .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0, .null, .str label],
             mlocs, {}, { theme := tr0 }⟩ =
          Jvm.runJvmResFast umTcrBaseHooks 56 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog 50
            (TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog.drop 50)
            ⟨50, [], mlocs, {}, hp1⟩ := by
        simpa [umTcrApplyModOps, umTcrExitModOps, hp1] using hStep
      have hMap :
          (Jvm.runJvmResFast umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog 0
              TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog
              (umTcrInitState [(0, .str label), (1, .ext .unitObj), (2, .ext .composer), (3, .i32 0)]
                { theme := tr0 })).map (fun p => (p.1, p.2.heap)) =
            some (.ext .unitObj, hp1) := by
        rw [hFast, hJh, hHp, umTcr_tfd_lam42_drop49, hStep']
        exact umTcr_tfd_lam42_phase2 mlocs hp1
      cases hr : Jvm.runJvmResFast umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog 0
          TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog
          (umTcrInitState [(0, .str label), (1, .ext .unitObj), (2, .ext .composer), (3, .i32 0)]
            { theme := tr0 }) with
      | none => simp [hr] at hMap
      | some q =>
        rcases q with ⟨rv, stLbl⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨rfl, hh⟩
        exact ⟨stLbl, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr,
          by simp [hh, hp1, tr0, umTcrDropdownLabelTrack, umTcrTrackOnBg, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame]⟩

private def umTcrTfdMenuTarget : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4$0$1:(Lkotlinx/collections/immutable/ImmutableList;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/MutableState;Landroidx/compose/foundation/layout/ColumnScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private theorem umTcr_runLeaf_tfdMenu (caps callArgs : List UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    umTcrRunLeafComposable (.composableLambda umTcrTfdMenuTarget caps) callArgs jh hp =
      some (jh, { hp with deferredCalls := hp.deferredCalls ++ [(331, caps ++ callArgs, hp.theme)] }) := by
  have hSz : umTcrTfdMenuTarget.utf8ByteSize = 331 := by jvm_rfl
  unfold umTcrRunLeafComposable umTcrRecordDeferred
  dsimp only
  simp only [hSz]

private theorem umTcr_tfd_lam44_drop190 :
    TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 190 =
      .invokevirtual "androidx/compose/material3/OutlinedTextFieldDefaults" "Container-4EFweAY" umTcrContainerDesc ::
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 191 := rfl

private theorem umTcr_tfd_lam44_drop257 :
    TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 257 =
      .invokestatic "androidx/compose/material3/SkikoMenu_skikoKt" "DropdownMenu-IlH_yew" umTcrDropdownMenuDesc ::
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 258 := rfl

private theorem umTcr_tfd_lam44_phase1
    (tr0 : SoundThemeTrack) (o1 o2 : UmTcrDropdownOption) :
    (Jvm.stepFastN umTcrLayer1Hooks 181 400 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
        (umTcrInitState
          (umTcrArgsToSlots 0
            [.ext .interactionSource, .ext .mutableExpanded, .ext (.optionList [o1, o2]),
             .ext (.lambdaVal "setValue" []), .ext .composer, .i32 0])
          { theme := tr0, dropdownExpanded := true })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 p.2.2.2.locals 1, p.2.2.2.locals 2, p.2.2.2.locals 3,
                 p.2.2.2.locals 9, p.2.2.2.locals 15, p.2.2.2.locals 22, p.2.2.2.locals 28, p.2.2.2.locals 31)) =
    some (219, 190, TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 190, 190,
      [.i32 248, .i32 100663734, .ext .composer, .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0),
       .null, .null, .null, .ext .interactionSource, .i32 0, .i32 1, .ext .outlinedTextFieldDefaults],
      {}, { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] },
      .ext .mutableExpanded, .ext (.optionList [o1, o2]), .ext (.lambdaVal "setValue" []),
      .ext .composer, .ext .composer, .ext .composer, .ext .composer, .ext .composer) := by
  jvm_rfl

private theorem umTcr_tfd_lam44_phase2
    (tr0 : SoundThemeTrack) (o1 o2 : UmTcrDropdownOption) (rest : Nat → UmTcrVal) :
    let locs := umTcrOverrideLocals
      [(1, .ext .mutableExpanded), (2, .ext (.optionList [o1, o2])), (3, .ext (.lambdaVal "setValue" [])),
       (9, .ext .composer), (15, .ext .composer), (22, .ext .composer), (28, .ext .composer), (31, .ext .composer)]
      rest
    let onDismiss : UmTcrVal := .ext (.lambdaVal
      "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4$0$0$0:(Landroidx/compose/runtime/MutableState;)Lkotlin/Unit;"
      [.ext .mutableExpanded])
    let menuLam : UmTcrExt := .composableLambda umTcrTfdMenuTarget
      [.ext (.optionList [o1, o2]), .ext (.lambdaVal "setValue" []), .ext .mutableExpanded]
    (Jvm.stepFastN umTcrLayer1Hooks 65 218 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 191
        (TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 191)
        ⟨191, [], locs, {}, { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] }⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 p.2.2.2.locals 9, p.2.2.2.locals 15, p.2.2.2.locals 22, p.2.2.2.locals 28, p.2.2.2.locals 31)) =
    some (153, 257, TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 257, 257,
      [.i32 2044, .i32 48, .i32 48, .ext .composer, .ext menuLam, .null, .f32 (Float32.ofBits 0),
       .f32 (Float32.ofBits 0), .i64 0, .null, .null, .null, .i64 0, .null, onDismiss, .i32 1],
      {}, { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] },
      .ext .composer, .ext .composer, .ext .composer, .ext .composer, .ext .composer) := by
  intro locs onDismiss menuLam; jvm_rfl

private theorem umTcr_tfd_lam44_phase3
    (rest : Nat → UmTcrVal) (hp2 : UmTcrHeap) :
    let locs := umTcrOverrideLocals
      [(9, .ext .composer), (15, .ext .composer), (22, .ext .composer), (28, .ext .composer), (31, .ext .composer)]
      rest
    (Jvm.runJvmResFast umTcrLayer1Hooks 152 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 258
        (TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 258)
        ⟨258, [], locs, {}, { hp2 with nodeModDepthStack := [0] }⟩).map (fun p => (p.1, p.2.heap)) =
      some (.ext .unitObj, { hp2 with nodeModDepthStack := [] }) := by
  intro locs; jvm_rfl

private theorem umTcr_tfd_stage3_menu
    (s : M3ColorSchemeModel) (bg : BgProvenance) (o1 o2 : UmTcrDropdownOption) :
    let tr0 := umTcrTrackOnBg s bg .onSurface s.onSurface
    ∃ stMid,
      Jvm.runJvmRes umTcrLayer1Hooks 400 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
        (umTcrInitState
          (umTcrArgsToSlots 0
            [.ext .interactionSource, .ext .mutableExpanded, .ext (.optionList [o1, o2]),
             .ext (.lambdaVal "setValue" []), .ext .composer, .i32 0])
          { theme := tr0, dropdownExpanded := true }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.deferredCalls =
        [(331,
          [.ext (.optionList [o1, o2]), .ext (.lambdaVal "setValue" []), .ext .mutableExpanded,
           .ext .columnScope, .ext .composer, .i32 0],
          tr0.enterOpaqueSurface .surfaceContainer)] := by
  intro tr0
  have h1 := umTcr_tfd_lam44_phase1 tr0 o1 o2
  cases hs1 : Jvm.stepFastN umTcrLayer1Hooks 181 400 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
      (umTcrInitState
        (umTcrArgsToSlots 0
          [.ext .interactionSource, .ext .mutableExpanded, .ext (.optionList [o1, o2]),
           .ext (.lambdaVal "setValue" []), .ext .composer, .i32 0])
        { theme := tr0, dropdownExpanded := true }) with
  | none => simp [hs1] at h1
  | some p1 =>
    rcases p1 with ⟨r1, np1, mi1, st1⟩
    cases st1 with
    | mk pc1 stk1 locs1 jh1 hp1 =>
      simp only [hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh1, hHp1, hL1, hL2, hL3, hL9, hL15, hL22, hL28, hL31⟩
      have hLoc1 : locs1 = umTcrOverrideLocals
          [(1, .ext .mutableExpanded), (2, .ext (.optionList [o1, o2])), (3, .ext (.lambdaVal "setValue" [])),
           (9, .ext .composer), (15, .ext .composer), (22, .ext .composer), (28, .ext .composer), (31, .ext .composer)]
          locs1 :=
        umTcr_eq_overrideLocals _ locs1 (by simp [hL1, hL2, hL3, hL9, hL15, hL22, hL28, hL31])
      have hFast1 := Jvm.runJvmResFast_of_stepFastN umTcrLayer1Hooks 181 400
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog _ _ _ _ _ hs1
      have hStep190 := Jvm.runJvmResFast_invokevirtual_step umTcrLayer1Hooks (f := 218)
        (prog := TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog) (pc := 190) (pc0 := 190)
        (rest := TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 191)
        (umTcr_stepInvokeVirtual_container_def248 umTcrLayer1Disp 190
          (.i32 1) (.i32 0) (.ext .interactionSource) .null .null .null
          (.f32 (Float32.ofBits 0)) (.f32 (Float32.ofBits 0)) (.i32 100663734)
          [] locs1 {} { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] } rfl)
      have h2 := umTcr_tfd_lam44_phase2 tr0 o1 o2 locs1
      cases hs2 : Jvm.stepFastN umTcrLayer1Hooks 65 218 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 191
          (TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 191)
          ⟨191, [], umTcrOverrideLocals
            [(1, .ext .mutableExpanded), (2, .ext (.optionList [o1, o2])), (3, .ext (.lambdaVal "setValue" [])),
             (9, .ext .composer), (15, .ext .composer), (22, .ext .composer), (28, .ext .composer), (31, .ext .composer)]
            locs1,
           {}, { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] }⟩ with
      | none => simp [hs2] at h2
      | some p2 =>
        rcases p2 with ⟨r2, np2, mi2, st2⟩
        cases st2 with
        | mk pc2 stk2 locs2 jh2 hp2 =>
          simp only [hs2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
          rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, hJh2, hHp2, h2L9, h2L15, h2L22, h2L28, h2L31⟩
          have hLoc2 : locs2 = umTcrOverrideLocals
              [(9, .ext .composer), (15, .ext .composer), (22, .ext .composer), (28, .ext .composer), (31, .ext .composer)]
              locs2 :=
            umTcr_eq_overrideLocals _ locs2 (by simp [h2L9, h2L15, h2L22, h2L28, h2L31])
          have hFast2 := Jvm.runJvmResFast_of_stepFastN umTcrLayer1Hooks 65 218
            TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 191
            (TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 191) _ _ _ _ _ hs2
          let hpMenuIn : UmTcrHeap :=
            { theme := tr0.enterOpaqueSurface .surfaceContainer, dropdownExpanded := true, nodeModDepthStack := [0] }
          let hpMenuOut : UmTcrHeap :=
            { hpMenuIn with
              deferredCalls :=
                [(331,
                  [.ext (.optionList [o1, o2]), .ext (.lambdaVal "setValue" []), .ext .mutableExpanded,
                   .ext .columnScope, .ext .composer, .i32 0],
                  tr0.enterOpaqueSurface .surfaceContainer)] }
          have hMenuRun :
              umTcrLayer1Disp.runComposableFn
                (.composableLambda umTcrTfdMenuTarget
                  [.ext (.optionList [o1, o2]), .ext (.lambdaVal "setValue" []), .ext .mutableExpanded])
                [.ext .columnScope, .ext .composer, .i32 0] {} hpMenuIn = some ({}, hpMenuOut) := by
            rw [umTcrLayer1Disp_run, umTcr_runLeaf_tfdMenu]
            rfl
          have hStep257 := Jvm.runJvmResFast_invokestatic_step umTcrLayer1Hooks (f := 152)
            (prog := TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog) (pc := 257) (pc0 := 257)
            (rest := TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 258)
            (umTcr_stepInvokeStatic_dropdownMenu_exp1_def2044 umTcrLayer1Disp 257
              (.ext (.lambdaVal
                "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4$0$0$0:(Landroidx/compose/runtime/MutableState;)Lkotlin/Unit;"
                [.ext .mutableExpanded]))
              (.i64 0) .null .null .null (.f32 (Float32.ofBits 0)) .null (.i32 48) (.i32 48)
              0 (Float32.ofBits 0)
              (.composableLambda umTcrTfdMenuTarget
                [.ext (.optionList [o1, o2]), .ext (.lambdaVal "setValue" []), .ext .mutableExpanded])
              [] locs2 {} {} { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] } hpMenuOut
              rfl hMenuRun)
          let hpAfterMenu : UmTcrHeap := { hpMenuOut with theme := hpMenuOut.theme.exitFrame }
          have hMap :
              (Jvm.runJvmResFast umTcrLayer1Hooks 400 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
                  TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
                  (umTcrInitState
                    (umTcrArgsToSlots 0
                      [.ext .interactionSource, .ext .mutableExpanded, .ext (.optionList [o1, o2]),
                       .ext (.lambdaVal "setValue" []), .ext .composer, .i32 0])
                    { theme := tr0, dropdownExpanded := true })).map (fun p => (p.1, p.2.heap)) =
                some (.ext .unitObj, { hpAfterMenu with nodeModDepthStack := [] }) := by
            rw [hFast1, hJh1, hHp1, umTcr_tfd_lam44_drop190, hStep190]
            have hSt1 : (⟨191, [], locs1, {}, { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] }⟩ : UmTcrState) =
                ⟨191, [], umTcrOverrideLocals
                  [(1, .ext .mutableExpanded), (2, .ext (.optionList [o1, o2])), (3, .ext (.lambdaVal "setValue" [])),
                   (9, .ext .composer), (15, .ext .composer), (22, .ext .composer), (28, .ext .composer), (31, .ext .composer)]
                  locs1,
                 {}, { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] }⟩ :=
              congrArg (fun l => (⟨191, [], l, {}, { theme := tr0, dropdownExpanded := true, nodeModDepthStack := [0] }⟩ : UmTcrState)) hLoc1
            rw [hSt1, hFast2, hJh2, hHp2, umTcr_tfd_lam44_drop257, hStep257]
            have hSt2 : (⟨258, [], locs2, {}, hpAfterMenu⟩ : UmTcrState) =
                ⟨258, [], umTcrOverrideLocals
                  [(9, .ext .composer), (15, .ext .composer), (22, .ext .composer), (28, .ext .composer), (31, .ext .composer)]
                  locs2,
                 {}, { hpAfterMenu with nodeModDepthStack := [0] }⟩ :=
              congrArg (fun l => (⟨258, [], l, {}, { hpAfterMenu with nodeModDepthStack := [0] }⟩ : UmTcrState)) hLoc2
            rw [hSt2]
            exact umTcr_tfd_lam44_phase3 locs2 hpAfterMenu
          cases hr : Jvm.runJvmResFast umTcrLayer1Hooks 400 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
              TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
              (umTcrInitState
                (umTcrArgsToSlots 0
                  [.ext .interactionSource, .ext .mutableExpanded, .ext (.optionList [o1, o2]),
                   .ext (.lambdaVal "setValue" []), .ext .composer, .i32 0])
                { theme := tr0, dropdownExpanded := true }) with
          | none => simp [hr] at hMap
          | some q =>
            rcases q with ⟨rv, stMid⟩
            simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
            rcases hMap with ⟨rfl, hh⟩
            exact ⟨stMid, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, by simp [hh, hpAfterMenu, hpMenuOut]⟩

private def umTcrTfdItemTextTarget : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4$0$1$0$0:(Lcom/alexvanyo/composelife/ui/mobile/component/DropdownOption;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private theorem umTcr_tfd_itemText_drop50 :
    TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog.drop 50 =
      .invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" umTcrTextDesc ::
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog.drop 51 := rfl

private theorem umTcr_tfd_itemText_phase1 (opt : UmTcrDropdownOption) (hp0 : UmTcrHeap) :
    (Jvm.stepFastN umTcrBaseHooks 44 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog 0
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 [.ext (.dropdownOption opt), .ext .composer, .i32 0]) hp0 {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap)) =
    some (56, 50, TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog.drop 50, 50,
      [.i32 262142, .i32 0, .i32 0, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
       .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0, .null, .str opt.displayText],
      {}, hp0) := by
  jvm_rfl

private theorem umTcr_tfd_itemText_phase2 (locs : Nat → UmTcrVal) (hp1 : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrBaseHooks 55 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog 51
        (TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog.drop 51)
        ⟨51, [], locs, {}, hp1⟩).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
      some (.ext .unitObj, {}, hp1) := by
  jvm_rfl

private theorem umTcr_tfd_itemText_eval (opt : UmTcrDropdownOption) (hp0 : UmTcrHeap) :
    umTcrRunLeafComposable (.composableLambda umTcrTfdItemTextTarget [.ext (.dropdownOption opt)])
      [.ext .composer, .i32 0] {} hp0 =
    some ({}, { hp0 with theme := hp0.theme.recordText opt.displayText none none hp0.currentEnabled 14 false }) := by
  let hp1 : UmTcrHeap := { hp0 with theme := hp0.theme.recordText opt.displayText none none hp0.currentEnabled 14 false }
  have h1 := umTcr_tfd_itemText_phase1 opt hp0
  cases hs : Jvm.stepFastN umTcrBaseHooks 44 100
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog 0
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog
      (umTcrInitState (umTcrArgsToSlots 0 [.ext (.dropdownOption opt), .ext .composer, .i32 0]) hp0 {}) with
  | none => simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp⟩
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrBaseHooks 44 100
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog 0
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog _ _ _ _ _ hs
      have hStep := Jvm.runJvmResFast_invokestatic_step umTcrBaseHooks (f := 55)
        (prog := TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog) (pc := 50) (pc0 := 50)
        (rest := TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog.drop 51)
        (umTcr_stepInvokeStatic_text {} 50 opt.displayText .null [] 0
          .null (.i64 0) .null .null .null (.i64 0) .null .null (.i64 0)
          (.i32 0) (.i32 0) (.i32 0) (.i32 0) .null .null (.i32 0) (.i32 0) 262142
          [] mlocs {} hp0 rfl rfl (by decide) (by decide))
      have hStep' :
          Jvm.runJvmResFast umTcrBaseHooks 56 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog 50
            (.invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" umTcrTextDesc ::
              TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog.drop 51)
            ⟨50,
             [.i32 262142, .i32 0, .i32 0, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
              .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0, .null, .str opt.displayText],
             mlocs, {}, hp0⟩ =
          Jvm.runJvmResFast umTcrBaseHooks 55 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog 51
            (TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog.drop 51)
            ⟨51, [], mlocs, {}, hp1⟩ := by
        simpa [umTcrApplyModOps, umTcrExitModOps, hp1] using hStep
      have hMap :
          (Jvm.runJvmResFast umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog 0
              TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog
              (umTcrInitState (umTcrArgsToSlots 0 [.ext (.dropdownOption opt), .ext .composer, .i32 0]) hp0 {})).map
            (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
            some (.ext .unitObj, {}, hp1) := by
        rw [hFast, hJh, hHp, umTcr_tfd_itemText_drop50, hStep']
        exact umTcr_tfd_itemText_phase2 mlocs hp1
      have hSz : umTcrTfdItemTextTarget.utf8ByteSize = 233 := by jvm_rfl
      rw [umTcrRunLeafComposable_size233 _ hSz]
      exact umTcrEvalVoid_of_map hMap

private theorem umTcr_tfd_items_drop117 :
    TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog.drop 117 =
      .invokestatic "androidx/compose/material3/SkikoMenu_skikoKt" "DropdownMenuItem" umTcrDropdownMenuItemDesc ::
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog.drop 118 := rfl

private def umTcrTfdItemsLoopLocs : List (Nat × UmTcrVal) :=
  [(1, .ext (.lambdaVal "setValue" [])), (2, .ext .mutableExpanded),
   (4, .ext .composer), (8, .ext .optionIterHandle)]

private def umTcrTfdItemClickTarget : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4$0$1$0$1$0:(Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/ui/mobile/component/DropdownOption;Landroidx/compose/runtime/MutableState;)Lkotlin/Unit;"

private theorem umTcr_tfd_items_phase1
    (trM : SoundThemeTrack) (o1 o2 : UmTcrDropdownOption) :
    (Jvm.stepFastN umTcrLayer1Hooks 106 300 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog 0
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
        (umTcrInitState
          (umTcrArgsToSlots 0
            [.ext (.optionList [o1, o2]), .ext (.lambdaVal "setValue" []), .ext .mutableExpanded,
             .ext .columnScope, .ext .composer, .i32 0])
          { theme := trM, dropdownExpanded := true })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 umTcrTfdItemsLoopLocs.map (fun q => p.2.2.2.locals q.1))) =
    some (194, 117, TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog.drop 117, 117,
      [.i32 500, .i32 6, .ext .composer, .null, .null, .null, .i32 0, .null, .null, .null,
       .ext (.lambdaVal umTcrTfdItemClickTarget
         [.ext (.lambdaVal "setValue" []), .ext (.dropdownOption o1), .ext .mutableExpanded]),
       .ext (.composableLambda umTcrTfdItemTextTarget [.ext (.dropdownOption o1)])],
      {}, { theme := trM, dropdownExpanded := true, dropdownIterRem := [o2] },
      umTcrTfdItemsLoopLocs.map Prod.snd) := by
  jvm_rfl

private theorem umTcr_tfd_items_phase2
    (tr1 : SoundThemeTrack) (o2 : UmTcrDropdownOption) (rest : Nat → UmTcrVal) :
    (Jvm.stepFastN umTcrLayer1Hooks 80 193 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog 118
        (TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog.drop 118)
        ⟨118, [], umTcrOverrideLocals umTcrTfdItemsLoopLocs rest, {},
         { theme := tr1, dropdownExpanded := true, dropdownIterRem := [o2] }⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 umTcrTfdItemsLoopLocs.map (fun q => p.2.2.2.locals q.1))) =
    some (113, 117, TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog.drop 117, 117,
      [.i32 500, .i32 6, .ext .composer, .null, .null, .null, .i32 0, .null, .null, .null,
       .ext (.lambdaVal umTcrTfdItemClickTarget
         [.ext (.lambdaVal "setValue" []), .ext (.dropdownOption o2), .ext .mutableExpanded]),
       .ext (.composableLambda umTcrTfdItemTextTarget [.ext (.dropdownOption o2)])],
      {}, { theme := tr1, dropdownExpanded := true, dropdownIterRem := [] },
      umTcrTfdItemsLoopLocs.map Prod.snd) := by
  jvm_rfl

private theorem umTcr_tfd_items_phase3
    (tr2 : SoundThemeTrack) (rest : Nat → UmTcrVal) :
    (Jvm.runJvmResFast umTcrLayer1Hooks 112 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog 118
        (TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog.drop 118)
        ⟨118, [], umTcrOverrideLocals umTcrTfdItemsLoopLocs rest, {},
         { theme := tr2, dropdownExpanded := true, dropdownIterRem := [] }⟩).map
      (fun p => (p.1, p.2.heap.theme)) =
      some (.ext .unitObj, tr2) := by
  jvm_rfl

private theorem umTcr_tfd_stage4_items
    (s : M3ColorSchemeModel) (bg : BgProvenance) (o1 o2 : UmTcrDropdownOption) :
    let tr0 := umTcrTrackOnBg s bg .onSurface s.onSurface
    let menuBg : BgProvenance :=
      if (composeColorToRgba s.surfaceContainer).a == 255 then
        .m3OpaqueRole .surfaceContainer s.surfaceContainer
      else .unverifiedManualBackground "translucent Surface color"
    ∃ stItems,
      Jvm.runJvmRes umTcrLayer1Hooks 300 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
        (umTcrInitState
          (umTcrArgsToSlots 0
            [.ext (.optionList [o1, o2]), .ext (.lambdaVal "setValue" []), .ext .mutableExpanded,
             .ext .columnScope, .ext .composer, .i32 0])
          { theme := tr0.enterOpaqueSurface .surfaceContainer, dropdownExpanded := true }) =
        some (.ext .unitObj, stItems) ∧
      stItems.heap.theme.emittedTexts =
        [ { label := o1.displayText, bg := menuBg, fgRole := some .onSurface, fgColor := s.onSurface,
            enabled := true, ancestorOpaque := true, fontSizeSp := 14, isBold := false },
          { label := o2.displayText, bg := menuBg, fgRole := some .onSurface, fgColor := s.onSurface,
            enabled := true, ancestorOpaque := true, fontSizeSp := 14, isBold := false } ] := by
  intro tr0 menuBg
  let trM := tr0.enterOpaqueSurface .surfaceContainer
  let tr1 := trM.recordText o1.displayText none none true 14 false
  let tr2 := tr1.recordText o2.displayText none none true 14 false
  have h1 := umTcr_tfd_items_phase1 trM o1 o2
  cases hs1 : Jvm.stepFastN umTcrLayer1Hooks 106 300 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog 0
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
      (umTcrInitState
        (umTcrArgsToSlots 0
          [.ext (.optionList [o1, o2]), .ext (.lambdaVal "setValue" []), .ext .mutableExpanded,
           .ext .columnScope, .ext .composer, .i32 0])
        { theme := trM, dropdownExpanded := true }) with
  | none =>
    dsimp only [trM, tr0] at hs1 h1
    simp [hs1] at h1
  | some p1 =>
    rcases p1 with ⟨rem1, np1, mi1, st1⟩
    cases st1 with
    | mk pc1 stk1 locs1 jh1 hp1 =>
      dsimp only [trM, tr0] at hs1 h1
      simp only [hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hj1, hh1, hLocs1⟩
      have hLocEq1 : locs1 = umTcrOverrideLocals umTcrTfdItemsLoopLocs locs1 :=
        umTcr_eq_overrideLocals _ locs1 hLocs1
      have hFast1 := Jvm.runJvmResFast_of_stepFastN umTcrLayer1Hooks 106 300
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog 0
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog _ _ _ _ _ hs1
      have hItem1 :
          umTcrLayer1Disp.runComposableFn
            (.composableLambda umTcrTfdItemTextTarget [.ext (.dropdownOption o1)])
            [.ext .composer, .i32 0] {} { theme := trM, dropdownExpanded := true, dropdownIterRem := [o2] } =
          some ({}, { theme := tr1, dropdownExpanded := true, dropdownIterRem := [o2] }) := by
        rw [umTcrLayer1Disp_run]
        exact umTcr_tfd_itemText_eval o1 { theme := trM, dropdownExpanded := true, dropdownIterRem := [o2] }
      have hStep1 := Jvm.runJvmResFast_invokestatic_step umTcrLayer1Hooks (f := 193)
        (prog := TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog) (pc := 117) (pc0 := 117)
        (rest := TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog.drop 118)
        (umTcr_stepInvokeStatic_dropdownMenuItem_def500 umTcrLayer1Disp 117
          (.composableLambda umTcrTfdItemTextTarget [.ext (.dropdownOption o1)])
          (.ext (.lambdaVal umTcrTfdItemClickTarget
            [.ext (.lambdaVal "setValue" []), .ext (.dropdownOption o1), .ext .mutableExpanded]))
          .null .null .null .null .null (.i32 6) 0 [] locs1 {} {}
          { theme := trM, dropdownExpanded := true, dropdownIterRem := [o2] }
          { theme := tr1, dropdownExpanded := true, dropdownIterRem := [o2] } rfl hItem1)
      have h2 := umTcr_tfd_items_phase2 tr1 o2 locs1
      cases hs2 : Jvm.stepFastN umTcrLayer1Hooks 80 193
          TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog 118
          (TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog.drop 118)
          ⟨118, [], umTcrOverrideLocals umTcrTfdItemsLoopLocs locs1, {},
           { theme := tr1, dropdownExpanded := true, dropdownIterRem := [o2] }⟩ with
      | none => simp [hs2] at h2
      | some p2 =>
        rcases p2 with ⟨rem2, np2, mi2, st2⟩
        cases st2 with
        | mk pc2 stk2 locs2 jh2 hp2 =>
          simp only [hs2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
          rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, hj2, hh2, hLocs2⟩
          have hLocEq2 : locs2 = umTcrOverrideLocals umTcrTfdItemsLoopLocs locs2 :=
            umTcr_eq_overrideLocals _ locs2 hLocs2
          have hFast2 := Jvm.runJvmResFast_of_stepFastN umTcrLayer1Hooks 80 193
            TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog 118
            (TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog.drop 118) _ _ _ _ _ hs2
          have hItem2 :
              umTcrLayer1Disp.runComposableFn
                (.composableLambda umTcrTfdItemTextTarget [.ext (.dropdownOption o2)])
                [.ext .composer, .i32 0] {} { theme := tr1, dropdownExpanded := true, dropdownIterRem := [] } =
              some ({}, { theme := tr2, dropdownExpanded := true, dropdownIterRem := [] }) := by
            rw [umTcrLayer1Disp_run]
            exact umTcr_tfd_itemText_eval o2 { theme := tr1, dropdownExpanded := true, dropdownIterRem := [] }
          have hStep2 := Jvm.runJvmResFast_invokestatic_step umTcrLayer1Hooks (f := 112)
            (prog := TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog) (pc := 117) (pc0 := 117)
            (rest := TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog.drop 118)
            (umTcr_stepInvokeStatic_dropdownMenuItem_def500 umTcrLayer1Disp 117
              (.composableLambda umTcrTfdItemTextTarget [.ext (.dropdownOption o2)])
              (.ext (.lambdaVal umTcrTfdItemClickTarget
                [.ext (.lambdaVal "setValue" []), .ext (.dropdownOption o2), .ext .mutableExpanded]))
              .null .null .null .null .null (.i32 6) 0 [] locs2 {} {}
              { theme := tr1, dropdownExpanded := true, dropdownIterRem := [] }
              { theme := tr2, dropdownExpanded := true, dropdownIterRem := [] } rfl hItem2)
          have hMap :
              (Jvm.runJvmResFast umTcrLayer1Hooks 300 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog 0
                  TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
                  (umTcrInitState
                    (umTcrArgsToSlots 0
                      [.ext (.optionList [o1, o2]), .ext (.lambdaVal "setValue" []), .ext .mutableExpanded,
                       .ext .columnScope, .ext .composer, .i32 0])
                    { theme := trM, dropdownExpanded := true })).map (fun p => (p.1, p.2.heap.theme)) =
                some (.ext .unitObj, tr2) := by
            rw [hFast1, hj1, hh1, umTcr_tfd_items_drop117, hStep1]
            have hStEq1 : (⟨118, [], locs1, {}, { theme := tr1, dropdownExpanded := true, dropdownIterRem := [o2] }⟩ : UmTcrState) =
                ⟨118, [], umTcrOverrideLocals umTcrTfdItemsLoopLocs locs1, {},
                 { theme := tr1, dropdownExpanded := true, dropdownIterRem := [o2] }⟩ :=
              congrArg (fun l => (⟨118, [], l, {}, { theme := tr1, dropdownExpanded := true, dropdownIterRem := [o2] }⟩ : UmTcrState)) hLocEq1
            rw [hStEq1, hFast2, hj2, hh2, umTcr_tfd_items_drop117, hStep2]
            have hStEq2 : (⟨118, [], locs2, {}, { theme := tr2, dropdownExpanded := true, dropdownIterRem := [] }⟩ : UmTcrState) =
                ⟨118, [], umTcrOverrideLocals umTcrTfdItemsLoopLocs locs2, {},
                 { theme := tr2, dropdownExpanded := true, dropdownIterRem := [] }⟩ :=
              congrArg (fun l => (⟨118, [], l, {}, { theme := tr2, dropdownExpanded := true, dropdownIterRem := [] }⟩ : UmTcrState)) hLocEq2
            rw [hStEq2]
            exact umTcr_tfd_items_phase3 tr2 locs2
          cases hr : Jvm.runJvmResFast umTcrLayer1Hooks 300
              TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog 0
              TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
              (umTcrInitState
                (umTcrArgsToSlots 0
                  [.ext (.optionList [o1, o2]), .ext (.lambdaVal "setValue" []), .ext .mutableExpanded,
                   .ext .columnScope, .ext .composer, .i32 0])
                { theme := trM, dropdownExpanded := true }) with
          | none => simp [hr] at hMap
          | some q =>
            rcases q with ⟨rv, stItems⟩
            simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
            rcases hMap with ⟨rfl, ht⟩
            exact ⟨stItems, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr,
              by simp [ht, tr2, tr1, trM, tr0, menuBg, umTcrTrackOnBg, SoundThemeTrack.enterOpaqueSurface,
                   SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, m3ContentRoleFor, M3ColorSchemeModel.colorOfRole]⟩

private theorem umTcr_tfd_lam45_drop51 :
    TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog.drop 51 =
      .invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" umTcrTextDesc ::
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog.drop 52 := rfl

private theorem umTcr_tfd_lam45_phase1 (tr0 : SoundThemeTrack) (txt : String) :
    (Jvm.stepFastN umTcrBaseHooks 45 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog 0
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog
        (umTcrInitState [(0, .str txt), (1, .ext .composer), (2, .i32 0)] { theme := tr0 })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap)) =
    some (55, 51, TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog.drop 51, 51,
      [.i32 262140, .i32 0, .i32 48, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
       .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0,
       .ext (.modifier []), .str txt],
      {}, { theme := tr0 }) := by
  jvm_rfl

private theorem umTcr_tfd_lam45_phase2 (locs : Nat → UmTcrVal) (hp1 : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrBaseHooks 54 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog 52
        (TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog.drop 52)
        ⟨52, [], locs, {}, hp1⟩).map (fun p => (p.1, p.2.heap)) =
      some (.ext .unitObj, hp1) := by
  jvm_rfl

private theorem umTcr_tfd_stage5_cur
    (s : M3ColorSchemeModel) (bg : BgProvenance) (cur : UmTcrDropdownOption) :
    let tr0 := umTcrTrackOnBg s bg .onSurface s.onSurface
    ∃ stCur,
      Jvm.runJvmRes umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog
        (umTcrInitState [(0, .str cur.displayText), (1, .ext .composer), (2, .i32 0)]
          { theme := tr0 }) =
        some (.ext .unitObj, stCur) ∧
      stCur.heap.theme.emittedTexts =
        [ { label := cur.displayText, bg := bg, fgRole := some .onSurface, fgColor := s.onSurface,
            enabled := true, ancestorOpaque := true, fontSizeSp := 14, isBold := false } ] := by
  intro tr0
  let hp1 : UmTcrHeap := { theme := tr0.recordText cur.displayText none none true 14 false }
  have h1 := umTcr_tfd_lam45_phase1 tr0 cur.displayText
  cases hs : Jvm.stepFastN umTcrBaseHooks 45 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog 0
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog
      (umTcrInitState [(0, .str cur.displayText), (1, .ext .composer), (2, .i32 0)] { theme := tr0 }) with
  | none =>
    dsimp only [tr0] at hs h1
    simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      dsimp only [tr0] at hs h1
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp⟩
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrBaseHooks 45 100
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog 0 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog _ _ _ _ _ hs
      have hStep := Jvm.runJvmResFast_invokestatic_step umTcrBaseHooks (f := 54)
        (prog := TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog) (pc := 51) (pc0 := 51)
        (rest := TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog.drop 52)
        (umTcr_stepInvokeStatic_text {} 51 cur.displayText (.ext (.modifier [])) [] 0
          .null (.i64 0) .null .null .null (.i64 0) .null .null (.i64 0)
          (.i32 0) (.i32 0) (.i32 0) (.i32 0) .null .null (.i32 48) (.i32 0) 262140
          [] mlocs {} { theme := tr0 } rfl rfl (by decide) (by decide))
      have hStep' :
          Jvm.runJvmResFast umTcrBaseHooks 55 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog 51
            (.invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" umTcrTextDesc ::
              TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog.drop 52)
            ⟨51,
             [.i32 262140, .i32 0, .i32 48, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
              .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0,
              .ext (.modifier []), .str cur.displayText],
             mlocs, {}, { theme := tr0 }⟩ =
          Jvm.runJvmResFast umTcrBaseHooks 54 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog 52
            (TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog.drop 52)
            ⟨52, [], mlocs, {}, hp1⟩ := by
        simpa [umTcrApplyModOps, umTcrExitModOps, hp1] using hStep
      have hMap :
          (Jvm.runJvmResFast umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog 0
              TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog
              (umTcrInitState [(0, .str cur.displayText), (1, .ext .composer), (2, .i32 0)]
                { theme := tr0 })).map (fun p => (p.1, p.2.heap)) =
            some (.ext .unitObj, hp1) := by
        rw [hFast, hJh, hHp, umTcr_tfd_lam45_drop51, hStep']
        exact umTcr_tfd_lam45_phase2 mlocs hp1
      cases hr : Jvm.runJvmResFast umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog 0
          TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog
          (umTcrInitState [(0, .str cur.displayText), (1, .ext .composer), (2, .i32 0)]
            { theme := tr0 }) with
      | none => simp [hr] at hMap
      | some q =>
        rcases q with ⟨rv, stCur⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨rfl, hh⟩
        exact ⟨stCur, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr,
          by simp [hh, hp1, tr0, umTcrTrackOnBg, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame]⟩

theorem umTcr_textFieldDropdown_crossPlatform_roleSound
    (s : M3ColorSchemeModel)
    (hScOpaque : (composeColorToRgba s.surfaceContainer).a = 255)
    (label : String) (cur o1 o2 : UmTcrDropdownOption) :
    ∃ stOuter tr42 args44 tr44 tr45 stLbl stMid args4401 tr4401 stItems stCur,
      Jvm.runJvmRes umTcrLayer1Hooks 1200 TextFieldDropdownKt_TextFieldDropdown_prog
        (umTcrInitState (umTcrDropdownSlots label cur o1 o2)
          { theme := SoundThemeTrack.init s, dropdownExpanded := true }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls =
        [(229, [.str label, .ext .composer, .i32 0], tr42),
         (345, args44, tr44),
         (181, [.str cur.displayText, .ext .composer, .i32 0], tr45)] ∧
      Jvm.runJvmRes umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog
        (umTcrInitState [(0, .str label), (1, .ext .unitObj), (2, .ext .composer), (3, .i32 0)]
          { theme := tr42 }) =
        some (.ext .unitObj, stLbl) ∧
      Jvm.runJvmRes umTcrLayer1Hooks 400 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
        (umTcrInitState (umTcrArgsToSlots 0 args44)
          { theme := tr44, dropdownExpanded := true }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.deferredCalls = [(331, args4401, tr4401)] ∧
      Jvm.runJvmRes umTcrLayer1Hooks 300 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
        (umTcrInitState (umTcrArgsToSlots 0 args4401)
          { theme := tr4401, dropdownExpanded := true }) =
        some (.ext .unitObj, stItems) ∧
      Jvm.runJvmRes umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog
        (umTcrInitState [(0, .str cur.displayText), (1, .ext .composer), (2, .i32 0)]
          { theme := tr45 }) =
        some (.ext .unitObj, stCur) ∧
      stLbl.heap.theme.allTextsRoleSound = true ∧
      stItems.heap.theme.allTextsRoleSound = true ∧
      stCur.heap.theme.allTextsRoleSound = true := by
  let bg := BgProvenance.m3OpaqueRole .surface s.surface
  rcases umTcr_tfd_stage1_outer s bg label cur o1 o2 with ⟨stOuter, hr1, hd1⟩
  rcases umTcr_tfd_stage2_label s bg label with ⟨stLbl, hr2, htLbl⟩
  rcases umTcr_tfd_stage3_menu s bg o1 o2 with ⟨stMid, hr3, hd3⟩
  rcases umTcr_tfd_stage4_items s bg o1 o2 with ⟨stItems, hr4, htItems⟩
  rcases umTcr_tfd_stage5_cur s bg cur with ⟨stCur, hr5, htCur⟩
  refine ⟨stOuter, _, _, _, _, stLbl, stMid, _, _, stItems, stCur, hr1, hd1, hr2, hr3, hd3, hr4, hr5, ?_, ?_, ?_⟩
  · simp [SoundThemeTrack.allTextsRoleSound, htLbl, bg, SoundEmittedText.roleSound,
      BgProvenance.role?, m3RoleCompatible, isM3SurfaceRole]
  · simp [SoundThemeTrack.allTextsRoleSound, htItems, SoundEmittedText.roleSound,
      BgProvenance.role?, hScOpaque, m3RoleCompatible, m3ContentRoleFor, isM3SurfaceRole]
  · simp [SoundThemeTrack.allTextsRoleSound, htCur, bg, SoundEmittedText.roleSound,
      BgProvenance.role?, m3RoleCompatible, m3ContentRoleFor]

theorem umTcr_textFieldDropdown_desktop_wcagAA
    (darkTheme : Bool) (label : String) (cur o1 o2 : UmTcrDropdownOption)
    (a : Nat) (ha : a ≤ 39) :
    let s := m3DefaultColorScheme darkTheme
    (∃ stOuter tr42 args44 tr44 tr45 stLbl stMid args4401 tr4401 stItems stCur,
      Jvm.runJvmRes umTcrLayer1Hooks 1200 TextFieldDropdownKt_TextFieldDropdown_prog
        (umTcrInitState (umTcrDropdownSlots label cur o1 o2)
          { theme := SoundThemeTrack.init s, dropdownExpanded := true }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls =
        [(229, [.str label, .ext .composer, .i32 0], tr42),
         (345, args44, tr44),
         (181, [.str cur.displayText, .ext .composer, .i32 0], tr45)] ∧
      Jvm.runJvmRes umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog
        (umTcrInitState [(0, .str label), (1, .ext .unitObj), (2, .ext .composer), (3, .i32 0)]
          { theme := tr42 }) =
        some (.ext .unitObj, stLbl) ∧
      Jvm.runJvmRes umTcrLayer1Hooks 400 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
        (umTcrInitState (umTcrArgsToSlots 0 args44)
          { theme := tr44, dropdownExpanded := true }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.deferredCalls = [(331, args4401, tr4401)] ∧
      Jvm.runJvmRes umTcrLayer1Hooks 300 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
        (umTcrInitState (umTcrArgsToSlots 0 args4401)
          { theme := tr4401, dropdownExpanded := true }) =
        some (.ext .unitObj, stItems) ∧
      Jvm.runJvmRes umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog
        (umTcrInitState [(0, .str cur.displayText), (1, .ext .composer), (2, .i32 0)]
          { theme := tr45 }) =
        some (.ext .unitObj, stCur) ∧
      stLbl.heap.theme.allTextsRoleSound = true ∧ stLbl.heap.theme.allTextsWcagAA = true ∧
      stItems.heap.theme.allTextsRoleSound = true ∧ stItems.heap.theme.allTextsWcagAA = true ∧
      stCur.heap.theme.allTextsRoleSound = true ∧ stCur.heap.theme.allTextsWcagAA = true) ∧
    (∃ stOuter tr42 args44 tr44 tr45 stLbl stMid args4401 tr4401 stItems stCur,
      Jvm.runJvmRes umTcrLayer1Hooks 1200 TextFieldDropdownKt_TextFieldDropdown_prog
        (umTcrInitState (umTcrDropdownSlots label cur o1 o2)
          { theme := umTcrTrackOnTonalSurface s a, dropdownExpanded := true }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls =
        [(229, [.str label, .ext .composer, .i32 0], tr42),
         (345, args44, tr44),
         (181, [.str cur.displayText, .ext .composer, .i32 0], tr45)] ∧
      Jvm.runJvmRes umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog
        (umTcrInitState [(0, .str label), (1, .ext .unitObj), (2, .ext .composer), (3, .i32 0)]
          { theme := tr42 }) =
        some (.ext .unitObj, stLbl) ∧
      Jvm.runJvmRes umTcrLayer1Hooks 400 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
        (umTcrInitState (umTcrArgsToSlots 0 args44)
          { theme := tr44, dropdownExpanded := true }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.deferredCalls = [(331, args4401, tr4401)] ∧
      Jvm.runJvmRes umTcrLayer1Hooks 300 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
        (umTcrInitState (umTcrArgsToSlots 0 args4401)
          { theme := tr4401, dropdownExpanded := true }) =
        some (.ext .unitObj, stItems) ∧
      Jvm.runJvmRes umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog
        (umTcrInitState [(0, .str cur.displayText), (1, .ext .composer), (2, .i32 0)]
          { theme := tr45 }) =
        some (.ext .unitObj, stCur) ∧
      stLbl.heap.theme.allTextsRoleSound = true ∧ stLbl.heap.theme.allTextsWcagAA = true ∧
      stItems.heap.theme.allTextsRoleSound = true ∧ stItems.heap.theme.allTextsWcagAA = true ∧
      stCur.heap.theme.allTextsRoleSound = true ∧ stCur.heap.theme.allTextsWcagAA = true) := by
  intro s
  have hScOp : (composeColorToRgba s.surfaceContainer).a = 255 :=
    umTcr_m3Default_role_opaque darkTheme .surfaceContainer
  have hLblS := umTcr_opaqueRole_roleSound_and_wcagAA darkTheme label .surface .onSurfaceVariant rfl 14 false
  have hCurS := umTcr_opaqueRole_roleSound_and_wcagAA darkTheme cur.displayText .surface .onSurface rfl 14 false
  have hO1 := umTcr_opaqueRole_roleSound_and_wcagAA darkTheme o1.displayText .surfaceContainer .onSurface rfl 14 false
  have hO2 := umTcr_opaqueRole_roleSound_and_wcagAA darkTheme o2.displayText .surfaceContainer .onSurface rfl 14 false
  have hLblT := umTcr_tonalSurface_roleSound_and_wcagAA darkTheme label a ha true 14 false
  have hCurT := umTcr_tonalSurface_roleSound_and_wcagAA darkTheme cur.displayText a ha false 14 false
  let bgS := BgProvenance.m3OpaqueRole .surface s.surface
  let bgT := BgProvenance.m3TonalSurface s.surface s.surfaceTint a
  rcases umTcr_tfd_stage1_outer s bgS label cur o1 o2 with ⟨stO1, hr1, hd1⟩
  rcases umTcr_tfd_stage2_label s bgS label with ⟨stL1, hrL1, htL1⟩
  rcases umTcr_tfd_stage3_menu s bgS o1 o2 with ⟨stM1, hrM1, hdM1⟩
  rcases umTcr_tfd_stage4_items s bgS o1 o2 with ⟨stI1, hrI1, htI1⟩
  rcases umTcr_tfd_stage5_cur s bgS cur with ⟨stC1, hrC1, htC1⟩
  rcases umTcr_tfd_stage1_outer s bgT label cur o1 o2 with ⟨stO2, hr2, hd2⟩
  rcases umTcr_tfd_stage2_label s bgT label with ⟨stL2, hrL2, htL2⟩
  rcases umTcr_tfd_stage3_menu s bgT o1 o2 with ⟨stM2, hrM2, hdM2⟩
  rcases umTcr_tfd_stage4_items s bgT o1 o2 with ⟨stI2, hrI2, htI2⟩
  rcases umTcr_tfd_stage5_cur s bgT cur with ⟨stC2, hrC2, htC2⟩
  exact
    ⟨⟨stO1, _, _, _, _, stL1, stM1, _, _, stI1, stC1, hr1, hd1, hrL1, hrM1, hdM1, hrI1, hrC1,
      by simpa [SoundThemeTrack.allTextsRoleSound, htL1, bgS, M3ColorSchemeModel.colorOfRole] using hLblS.1,
      by simpa [SoundThemeTrack.allTextsWcagAA, htL1, bgS, M3ColorSchemeModel.colorOfRole] using hLblS.2,
      by simp only [SoundThemeTrack.allTextsRoleSound, htI1, hScOp, beq_self_eq_true, ↓reduceIte,
           List.all_cons, List.all_nil, Bool.and_true]
         exact Bool.and_eq_true_iff.mpr ⟨hO1.1, hO2.1⟩,
      by simp only [SoundThemeTrack.allTextsWcagAA, htI1, hScOp, beq_self_eq_true, ↓reduceIte,
           List.all_cons, List.all_nil, Bool.and_true]
         exact Bool.and_eq_true_iff.mpr ⟨hO1.2, hO2.2⟩,
      by simpa [SoundThemeTrack.allTextsRoleSound, htC1, bgS, M3ColorSchemeModel.colorOfRole] using hCurS.1,
      by simpa [SoundThemeTrack.allTextsWcagAA, htC1, bgS, M3ColorSchemeModel.colorOfRole] using hCurS.2⟩,
     ⟨stO2, _, _, _, _, stL2, stM2, _, _, stI2, stC2, hr2, hd2, hrL2, hrM2, hdM2, hrI2, hrC2,
      by simpa [SoundThemeTrack.allTextsRoleSound, htL2, bgT, M3ColorSchemeModel.colorOfRole] using hLblT.1,
      by simpa [SoundThemeTrack.allTextsWcagAA, htL2, bgT, M3ColorSchemeModel.colorOfRole] using hLblT.2,
      by simp only [SoundThemeTrack.allTextsRoleSound, htI2, hScOp, beq_self_eq_true, ↓reduceIte,
           List.all_cons, List.all_nil, Bool.and_true]
         exact Bool.and_eq_true_iff.mpr ⟨hO1.1, hO2.1⟩,
      by simp only [SoundThemeTrack.allTextsWcagAA, htI2, hScOp, beq_self_eq_true, ↓reduceIte,
           List.all_cons, List.all_nil, Bool.and_true]
         exact Bool.and_eq_true_iff.mpr ⟨hO1.2, hO2.2⟩,
      by simpa [SoundThemeTrack.allTextsRoleSound, htC2, bgT, M3ColorSchemeModel.colorOfRole] using hCurT.1,
      by simpa [SoundThemeTrack.allTextsWcagAA, htC2, bgT, M3ColorSchemeModel.colorOfRole] using hCurT.2⟩⟩

/-! ### Section 3.6: `ListDetailPaneScaffold` (`secondaryContainer` / `LocalBackgroundColor` / `Surface` / `contentColorFor`)
    (Chained Real Bytecode: `ListDetailPaneScaffold` -> `lambda$6` -> `lambda$6$0$1$0` -> `lambda$6$0$1$0$0`
     -> `lambda$4$0` -> `LabeledSwitch`, AND single-pane `AnimatedContent` -> `lambda$6$2` -> `lambda$6$2$0`/`1`) -/

theorem umTcr_localBackgroundColor_default_null :
    ∃ endSt,
      Jvm.runJvmRes umTcrBaseHooks 10 LocalBackgroundColorKt_LocalBackgroundColor_1_invoke_prog
        (umTcrInitState [(0, .ext .unitObj)]) =
        some (.null, endSt) := by
  jvm_prove

private def umTcrLd2PaneArgs6 (listLabel detailLabel : String) : List UmTcrVal :=
  [.i32 1, .ext .anchoredDraggableState, .ext .navTransitionIdle, .i32 1,
   .ext (.composableLambda umTcrMovableListTarget [.ext (.stateFn (.runLabeledSwitch listLabel true true))]),
   .ext (.composableLambda umTcrMovableDetailTarget [.ext (.stateFn (.runLocalBgSurfaceLabeledSwitch detailLabel false true))]),
   .f32 (Jvm.i32ToFloat32 200), .ext .composer, .i32 0]

private def umTcrLdLam6Hooks : Jvm.JvmHooks UmTcrExt UmTcrHeap :=
  umTcrMkHooks
    { runComposableFn := fun fn callArgs jh hp =>
        match fn with
        | .composableLambda target caps | .lambdaVal target caps =>
          umTcrRecordDeferred target caps callArgs jh hp
        | _ => none }

private def umTcrLd2PaneArgsList (listLabel : String) : List UmTcrVal :=
  [.ext (.stateFn (.runLabeledSwitch listLabel true true)), .ext .composer, .i32 6]

private def umTcrLd2PaneArgs6010 (detailLabel : String) : List UmTcrVal :=
  [.ext (.composableLambda umTcrMovableDetailTarget [.ext (.stateFn (.runLocalBgSurfaceLabeledSwitch detailLabel false true))]),
   .ext .composer, .i32 0]

private def umTcrLd6LocsAt594 (listLabel detailLabel : String) : Nat → UmTcrVal
  | 0 => .i32 1
  | 1 => .ext .anchoredDraggableState
  | 2 => .ext .navTransitionIdle
  | 3 => .i32 1
  | 4 => .ext (.composableLambda umTcrMovableListTarget [.ext (.stateFn (.runLabeledSwitch listLabel true true))])
  | 5 => .ext (.composableLambda umTcrMovableDetailTarget [.ext (.stateFn (.runLocalBgSurfaceLabeledSwitch detailLabel false true))])
  | 6 => .f32 (Jvm.i32ToFloat32 200)
  | 7 => .ext .composer
  | 9 => .ext .sealedEnumObj
  | 10 => .ext (.modifier [])
  | 11 => .heapRef 0
  | 12 => .ext .composer
  | 15 => .ext (.modifier [])
  | 16 => .ext .composer
  | 20 => .ext .compositionLocalMap
  | 21 => .ext (.modifier [])
  | 22 => .ext .composeUiNodeConstructor
  | 23 => .heapRef 1
  | 24 => .ext .composer
  | 27 => .ext .composer
  | 30 => .ext .composer
  | 32 => .ext (.modifier [])
  | 33 => .ext .composer
  | 36 => .ext (.arrangement "Top")
  | 37 => .ext (.alignment "Start")
  | 38 => .ext (.measurePolicy "Column")
  | 39 => .ext (.modifier [])
  | 40 => .ext (.measurePolicy "Box")
  | 41 => .ext .composer
  | 45 => .ext .compositionLocalMap
  | 46 => .ext (.modifier [])
  | 47 => .ext .composeUiNodeConstructor
  | 48 => .ext .composer
  | 51 => .ext .composer
  | 54 => .ext .composer
  | 56 => .i32 6
  | 57 => .ext .composer
  | 58 => .ext .boxScope
  | _ => .i32 0

private def umTcrLd6JvmHeapAt594 : Jvm.JvmHeap UmTcrExt :=
  { objects :=
      #[.instance "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1" [],
        .instance "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt$ListDetailPaneScaffold$lambda$6$$inlined$Layout$1" []] }

private def umTcrLd6HeapAt594 (s : M3ColorSchemeModel) (listLabel : String) (isDragged : Bool) : UmTcrHeap :=
  let tr6 := (SoundThemeTrack.init s).enterOpaqueSurface .surface
  { theme := tr6
    isDragged := isDragged
    nodeModDepthStack := [0]
    deferredCalls := [(205, umTcrLd2PaneArgsList listLabel, tr6)] }

private def umTcrLd6StateAt594 (rest : Nat → UmTcrVal)
    (s : M3ColorSchemeModel) (listLabel detailLabel : String) (isDragged : Bool) : UmTcrState :=
  { pc := 594
    stack := []
    locals := umTcrPrefixLocals 59 (umTcrLd6LocsAt594 listLabel detailLabel) rest
    jvmHeap := umTcrLd6JvmHeapAt594
    heap := umTcrLd6HeapAt594 s listLabel isDragged }

private theorem umTcr_ld_2pane_stage1_outer_map
    (s : M3ColorSchemeModel) (listLabel detailLabel : String) (isDragged : Bool) :
    (Jvm.runJvmResFast umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        (umTcrInitState
          [(0, .i32 1), (1, .i32 1),
           (2, .ext (.runLabeledSwitch listLabel true true)),
           (3, .ext (.runLocalBgSurfaceLabeledSwitch detailLabel false true)),
           (4, .ext (.lambdaVal "onBack" [])),
           (5, .ext (.modifier [])),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := SoundThemeTrack.init s, isDragged := isDragged })).map
      (fun p => (p.1, p.2.heap.deferredCalls)) =
      some (.unit,
        [(356, umTcrLd2PaneArgs6 listLabel detailLabel, (SoundThemeTrack.init s).enterOpaqueSurface .surface)]) := by
  jvm_rfl

private theorem umTcr_ld_2pane_stage1_outer
    (s : M3ColorSchemeModel) (listLabel detailLabel : String) (isDragged : Bool) :
    ∃ stOuter,
      Jvm.runJvmRes umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        (umTcrInitState
          [(0, .i32 1), (1, .i32 1),
           (2, .ext (.runLabeledSwitch listLabel true true)),
           (3, .ext (.runLocalBgSurfaceLabeledSwitch detailLabel false true)),
           (4, .ext (.lambdaVal "onBack" [])),
           (5, .ext (.modifier [])),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := SoundThemeTrack.init s, isDragged := isDragged }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls =
        [(356, umTcrLd2PaneArgs6 listLabel detailLabel, (SoundThemeTrack.init s).enterOpaqueSurface .surface)] := by
  have hMap := umTcr_ld_2pane_stage1_outer_map s listLabel detailLabel isDragged
  cases hr : Jvm.runJvmResFast umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog 0
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
      (umTcrInitState
        [(0, .i32 1), (1, .i32 1),
         (2, .ext (.runLabeledSwitch listLabel true true)),
         (3, .ext (.runLocalBgSurfaceLabeledSwitch detailLabel false true)),
         (4, .ext (.lambdaVal "onBack" [])),
         (5, .ext (.modifier [])),
         (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
        { theme := SoundThemeTrack.init s, isDragged := isDragged }) with
  | none => simp [hr] at hMap
  | some q =>
    rcases q with ⟨rv, stOuter⟩
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
    rcases hMap with ⟨rfl, hd⟩
    exact ⟨stOuter, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hd⟩

private theorem umTcr_ld_2pane_lam6_phase1
    (s : M3ColorSchemeModel) (listLabel detailLabel : String) (isDragged : Bool) :
    (Jvm.stepFastN umTcrLdLam6Hooks 560 2200 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd2PaneArgs6 listLabel detailLabel))
          { theme := (SoundThemeTrack.init s).enterOpaqueSurface .surface, isDragged := isDragged })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 (List.range 59).map p.2.2.2.locals)) =
    some (1640, 594, ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog.drop 594, 594, [],
          umTcrLd6JvmHeapAt594, umTcrLd6HeapAt594 s listLabel isDragged,
          (List.range 59).map (umTcrLd6LocsAt594 listLabel detailLabel)) := by
  jvm_rfl

private theorem umTcr_ld_2pane_lam6_phase2_dragFalse (rest : Nat → UmTcrVal)
    (s : M3ColorSchemeModel) (listLabel detailLabel : String) :
    let tr6 := (SoundThemeTrack.init s).enterOpaqueSurface .surface
    (Jvm.runJvmResFast umTcrLdLam6Hooks 1640 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog 594
        (ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog.drop 594)
        (umTcrLd6StateAt594 rest s listLabel detailLabel false)).map
      (fun p => (p.1, p.2.heap.dividerHandleColor, p.2.heap.dividerHandleRole, p.2.heap.deferredCalls)) =
    some (.ext .unitObj, some s.outline,
      some (umTcrLookupColorRole [(s.outline, .outline), (s.secondaryContainer, .secondaryContainer)] s.outline),
      [(205, umTcrLd2PaneArgsList listLabel, tr6),
       (209, umTcrLd2PaneArgs6010 detailLabel,
        { (match umTcrLookupColorRole [(s.secondaryContainer, .secondaryContainer)] s.secondaryContainer with
           | some r => tr6.enterOpaqueSurface r
           | none => tr6.enterDrawModifier "non-M3 Surface color") with scheme := s })]) := by
  intro tr6; jvm_rfl

private theorem umTcr_ld_2pane_lam6_phase2_dragTrue (rest : Nat → UmTcrVal)
    (s : M3ColorSchemeModel) (listLabel detailLabel : String) :
    let tr6 := (SoundThemeTrack.init s).enterOpaqueSurface .surface
    (Jvm.runJvmResFast umTcrLdLam6Hooks 1640 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog 594
        (ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog.drop 594)
        (umTcrLd6StateAt594 rest s listLabel detailLabel true)).map
      (fun p => (p.1, p.2.heap.dividerHandleColor, p.2.heap.dividerHandleRole, p.2.heap.deferredCalls)) =
    some (.ext .unitObj, some s.onSurface,
      some (umTcrLookupColorRole [(s.onSurface, .onSurface), (s.secondaryContainer, .secondaryContainer)] s.onSurface),
      [(205, umTcrLd2PaneArgsList listLabel, tr6),
       (209, umTcrLd2PaneArgs6010 detailLabel,
        { (match umTcrLookupColorRole [(s.secondaryContainer, .secondaryContainer)] s.secondaryContainer with
           | some r => tr6.enterOpaqueSurface r
           | none => tr6.enterDrawModifier "non-M3 Surface color") with scheme := s })]) := by
  intro tr6; jvm_rfl

private theorem umTcr_ld_2pane_stage2_lam6
    (s : M3ColorSchemeModel) (listLabel detailLabel : String) (isDragged : Bool) :
    let tr6 := (SoundThemeTrack.init s).enterOpaqueSurface .surface
    ∃ stMid,
      Jvm.runJvmRes umTcrLdLam6Hooks 2200 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd2PaneArgs6 listLabel detailLabel))
          { theme := tr6, isDragged := isDragged }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.dividerHandleColor = some (if isDragged then s.onSurface else s.outline) ∧
      stMid.heap.dividerHandleRole = some (some (if isDragged then .onSurface else .outline)) ∧
      stMid.heap.deferredCalls =
        [(205, umTcrLd2PaneArgsList listLabel, tr6),
         (209, umTcrLd2PaneArgs6010 detailLabel, tr6.enterOpaqueSurface .secondaryContainer)] := by
  intro tr6
  have h1 := umTcr_ld_2pane_lam6_phase1 s listLabel detailLabel isDragged
  cases hs : Jvm.stepFastN umTcrLdLam6Hooks 560 2200 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog 0
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
      (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd2PaneArgs6 listLabel detailLabel))
        { theme := tr6, isDragged := isDragged }) with
  | none =>
    dsimp only [tr6] at hs
    simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, nextInstrs, stMid0⟩
    cases stMid0 with
    | mk mpc mstk mlocs mjh mhp =>
      dsimp only [tr6] at hs
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlocs⟩
      have hlocEq : mlocs = umTcrPrefixLocals 59 (umTcrLd6LocsAt594 listLabel detailLabel) mlocs :=
        umTcr_eq_prefixLocals 59 mlocs _ hlocs
      have hFastEq := Jvm.runJvmResFast_of_stepFastN umTcrLdLam6Hooks 560 2200
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog _ 1640 594
        (ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog.drop 594) _ hs
      have hMidEq : (⟨594, [], mlocs, umTcrLd6JvmHeapAt594, umTcrLd6HeapAt594 s listLabel isDragged⟩ : UmTcrState) =
          umTcrLd6StateAt594 mlocs s listLabel detailLabel isDragged := by
        unfold umTcrLd6StateAt594
        exact congrArg (fun l => (⟨594, [], l, umTcrLd6JvmHeapAt594, umTcrLd6HeapAt594 s listLabel isDragged⟩ : UmTcrState)) hlocEq
      rw [hMidEq] at hFastEq
      have hMap :
          (Jvm.runJvmResFast umTcrLdLam6Hooks 2200 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog 0
              ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
              (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd2PaneArgs6 listLabel detailLabel))
                { theme := tr6, isDragged := isDragged })).map
            (fun p => (p.1, p.2.heap.dividerHandleColor, p.2.heap.dividerHandleRole, p.2.heap.deferredCalls)) =
          some (.ext .unitObj, some (if isDragged then s.onSurface else s.outline),
            some (some (if isDragged then .onSurface else .outline)),
            [(205, umTcrLd2PaneArgsList listLabel, tr6),
             (209, umTcrLd2PaneArgs6010 detailLabel, tr6.enterOpaqueSurface .secondaryContainer)]) := by
        rw [hFastEq]
        cases isDragged
        · have hp2 := umTcr_ld_2pane_lam6_phase2_dragFalse mlocs s listLabel detailLabel
          simp only [umTcrLookupColorRole, beq_self_eq_true, ↓reduceIte] at hp2
          exact hp2
        · have hp2 := umTcr_ld_2pane_lam6_phase2_dragTrue mlocs s listLabel detailLabel
          simp only [umTcrLookupColorRole, beq_self_eq_true, ↓reduceIte] at hp2
          exact hp2
      cases hr : Jvm.runJvmResFast umTcrLdLam6Hooks 2200 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog 0
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
          (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd2PaneArgs6 listLabel detailLabel))
            { theme := tr6, isDragged := isDragged }) with
      | none => simp [hr] at hMap
      | some q =>
        rcases q with ⟨rv, stMid⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨rfl, hCol, hRole, hDef⟩
        exact ⟨stMid, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hCol, hRole, hDef⟩

private theorem umTcr_ld_2pane_stage3a_list
    (s : M3ColorSchemeModel) (listLabel : String) :
    let tr6 := (SoundThemeTrack.init s).enterOpaqueSurface .surface
    ∃ stList,
      Jvm.runJvmRes umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd2PaneArgsList listLabel)) { theme := tr6 }) =
        some (.ext .unitObj, stList) ∧
      stList.heap.theme.emittedTexts =
        [ { label := listLabel
            bg := if (composeColorToRgba s.surface).a == 255 then
                    .m3OpaqueRole .surface s.surface
                  else .unverifiedManualBackground "translucent Surface color"
            fgRole := some .onSurface
            fgColor := s.onSurface
            enabled := true
            ancestorOpaque := true
            fontSizeSp := 14
            isBold := false } ] := by
  intro tr6
  rcases umTcr_ld_lam30_runJvmResFast_6 { theme := tr6 } listLabel true true with ⟨stList, hRun, _, hHp⟩
  exact ⟨stList, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hRun,
    by simp [hHp, tr6, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
         SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, m3ContentRoleFor, M3ColorSchemeModel.colorOfRole]⟩

private theorem umTcr_runLocalBgSurfaceLabeledSwitch_eval
    (hp0 : UmTcrHeap) (label : String) (checked enabled : Bool) :
    umTcrRunLeafComposable (.runLocalBgSurfaceLabeledSwitch label checked enabled)
      [.ext .composer, .i32 0] {} hp0 =
      some ({},
        { hp0 with
          theme := (hp0.theme.enterLocalBgSurface.recordText label none none hp0.currentEnabled 14 false).exitFrame }) := by
  rcases umTcr_labeledSwitch_runJvmResFast { hp0 with theme := hp0.theme.enterLocalBgSurface } #[]
      label checked enabled [] with ⟨endSt, hRun, hj, hh⟩
  rw [umTcrRunLeafComposable_runLocalBgSurfaceLabeledSwitch]
  have hRun' :
      Jvm.runJvmResFast umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog 0
        LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          (umTcrArgsToSlots 0
            [.str label, .i32 (if checked then 1 else 0),
             .ext (.lambdaVal "onCheckedChange" []), .ext (.modifier []),
             .i32 (if enabled then 1 else 0), .ext .interactionSource,
             .ext .composer, .i32 0, .i32 0])
          { hp0 with theme := hp0.theme.enterLocalBgSurface } {}) = some (.unit, endSt) := by
    rw [umTcrEmptyJvmHeap_eq, umTcrArgsToSlots_ls]
    exact hRun
  rw [umTcrBindExitFrame (umTcrEvalVoid_eq_of_runJvmResFast hRun')]
  exact congrArg some (Prod.ext hj (by rw [hh]; simp [umTcrApplyModOps, umTcrExitModOps]))

private def umTcrLam60100Target : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt.ListDetailPaneScaffold$lambda$6$0$1$0$0:(Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private theorem umTcr_runLayer3_lam60100 (detFn compV chV : UmTcrVal)
    (jh : Jvm.JvmHeap UmTcrExt) (hp : UmTcrHeap) :
    umTcrRunLayer3Composable (.composableLambda umTcrLam60100Target [detFn]) [compV, chV] jh hp =
      umTcrEvalVoid umTcrLayer2Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog
        [detFn, compV, chV] jh hp := by
  have hSz : umTcrLam60100Target.utf8ByteSize = 211 := by jvm_rfl
  unfold umTcrRunLayer3Composable umTcrRunLayer2Composable umTcrRunLeafComposable
  dsimp only
  simp only [hSz]

private theorem umTcr_ld_lam60100_drop28 :
    ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog.drop 28 =
      .invokeinterface "kotlin/jvm/functions/Function2" "invoke"
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" ::
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog.drop 29 := rfl

private theorem umTcr_ld_lam60100_phase1 (fn : UmTcrExt) (hp0 : UmTcrHeap) :
    (Jvm.stepFastN umTcrLayer2Hooks 22 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 [.ext fn, .ext .composer, .i32 0]) hp0 {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap)) =
    some (58, 28, ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog.drop 28, 28,
      [.boxedInt 6, .ext .composer, .ext fn], {}, hp0) := by
  jvm_rfl

private theorem umTcr_ld_lam60100_phase2 (locs : Nat → UmTcrVal) (hp1 : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrLayer2Hooks 57 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog 29
        (ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog.drop 29)
        ⟨29, [.ext .unitObj], locs, {}, hp1⟩).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
      some (.ext .unitObj, {}, hp1) := by
  jvm_rfl

private theorem umTcr_ld_lam6010_drop44 :
    ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog.drop 44 =
      .invokestatic "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider"
        "(Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" ::
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog.drop 45 := rfl

private theorem umTcr_ld_lam6010_phase1 (s : M3ColorSchemeModel) (detailLabel : String) :
    let tr6010 := ((SoundThemeTrack.init s).enterOpaqueSurface .surface).enterOpaqueSurface .secondaryContainer
    let detFn : UmTcrVal := .ext (.composableLambda umTcrMovableDetailTarget
      [.ext (.stateFn (.runLocalBgSurfaceLabeledSwitch detailLabel false true))])
    (Jvm.stepFastN umTcrLayer3Hooks 38 120 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd2PaneArgs6010 detailLabel)) { theme := tr6010 })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap)) =
    some (82, 44, ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog.drop 44, 44,
      [.i32 48, .ext .composer, .ext (.composableLambda umTcrLam60100Target [detFn]),
       .ext (.providedLocalBg s.secondaryContainer)],
      {}, { theme := tr6010, fetchedColorRoles := [(s.secondaryContainer, .secondaryContainer)] }) := by
  intro tr6010 detFn; jvm_rfl

private theorem umTcr_ld_lam6010_phase2 (locs : Nat → UmTcrVal) (hp1 : UmTcrHeap) :
    (Jvm.runJvmResFast umTcrLayer3Hooks 81 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog 45
        (ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog.drop 45)
        ⟨45, [], locs, {}, hp1⟩).map (fun p => (p.1, p.2.heap)) =
      some (.ext .unitObj, hp1) := by
  jvm_rfl

private theorem umTcr_ld_2pane_stage3b_detail
    (s : M3ColorSchemeModel) (detailLabel : String) :
    let tr6010 := ((SoundThemeTrack.init s).enterOpaqueSurface .surface).enterOpaqueSurface .secondaryContainer
    let r? := umTcrLookupColorRole [(s.secondaryContainer, .secondaryContainer)] s.secondaryContainer
    ∃ stDetail,
      Jvm.runJvmRes umTcrLayer3Hooks 120 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd2PaneArgs6010 detailLabel))
          { theme := tr6010 }) =
        some (.ext .unitObj, stDetail) ∧
      stDetail.heap.lastProvidedLocalBg = some (r?, s.secondaryContainer) ∧
      stDetail.heap.theme.emittedTexts =
        (((umTcrSetLocalBg tr6010 r? s.secondaryContainer).enterLocalBgSurface).recordText
          detailLabel none none true 14 false).emittedTexts := by
  intro tr6010 r?
  let hpPre : UmTcrHeap :=
    { theme := tr6010, fetchedColorRoles := [(s.secondaryContainer, .secondaryContainer)] }
  let hpProv : UmTcrHeap :=
    { hpPre with
      theme := umTcrSetLocalBg tr6010 r? s.secondaryContainer
      lastProvidedLocalBg := some (r?, s.secondaryContainer) }
  let hpEnd : UmTcrHeap :=
    { hpProv with
      theme := (hpProv.theme.enterLocalBgSurface.recordText detailLabel none none true 14 false).exitFrame }
  let detFn : UmTcrExt := .composableLambda umTcrMovableDetailTarget
    [.ext (.stateFn (.runLocalBgSurfaceLabeledSwitch detailLabel false true))]
  have hLam40 :
      umTcrLayer2Disp.runComposableFn detFn [.ext .composer, .i32 6] {} hpProv = some ({}, hpEnd) := by
    rw [umTcrLayer2Disp_run]
    have hp1 := umTcr_ld_lam40_phase1 hpProv (.runLocalBgSurfaceLabeledSwitch detailLabel false true)
    cases hs1 : Jvm.stepFastN umTcrLayer1Hooks 22 80
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog
        (umTcrInitState
          (umTcrArgsToSlots 0 [.ext (.stateFn (.runLocalBgSurfaceLabeledSwitch detailLabel false true)), .ext .composer, .i32 6])
          hpProv {}) with
    | none => simp [hs1] at hp1
    | some p1 =>
      rcases p1 with ⟨r1, np1, mi1, st1⟩
      cases st1 with
      | mk pc1 stk1 locs1 jh1 h1' =>
        simp only [hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp1
        rcases hp1 with ⟨rfl, rfl, rfl, rfl, rfl, hj1, hh1⟩
        have hf1 := Jvm.runJvmResFast_of_stepFastN umTcrLayer1Hooks 22 80
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog 0
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog _ _ _ _ _ hs1
        have hst1 := Jvm.runJvmResFast_invokeinterface_step umTcrLayer1Hooks (f := 57)
          (prog := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog) (pc := 29) (pc0 := 29)
          (rest := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog.drop 30)
          (umTcr_stepInvokeInterface_fn2 umTcrLayer1Disp 29 0
            (.runLocalBgSurfaceLabeledSwitch detailLabel false true) [] locs1 {} {} hpProv hpEnd
            (by rw [umTcrLayer1Disp_run]; exact umTcr_runLocalBgSurfaceLabeledSwitch_eval hpProv detailLabel false true))
        have hm1 :
            (Jvm.runJvmResFast umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog 0
                ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog
                (umTcrInitState
                  (umTcrArgsToSlots 0 [.ext (.stateFn (.runLocalBgSurfaceLabeledSwitch detailLabel false true)), .ext .composer, .i32 6])
                  hpProv {})).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
              some (.ext .unitObj, {}, hpEnd) := by
          rw [hf1, hj1, hh1, umTcr_ld_lam40_drop29, hst1]
          exact umTcr_ld_lam40_phase2 locs1 hpEnd
        rw [umTcr_runLayer2_movableDetail]
        exact umTcrEvalVoid_of_map hm1
  have hLam60100 :
      umTcrLayer3Disp.runComposableFn (.composableLambda umTcrLam60100Target [.ext detFn])
        [.ext .composer, .i32 0] {} hpProv = some ({}, hpEnd) := by
    rw [umTcrLayer3Disp_run]
    have hp1 := umTcr_ld_lam60100_phase1 detFn hpProv
    cases hs1 : Jvm.stepFastN umTcrLayer2Hooks 22 80
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 [.ext detFn, .ext .composer, .i32 0]) hpProv {}) with
    | none => simp [hs1] at hp1
    | some p1 =>
      rcases p1 with ⟨r1, np1, mi1, st1⟩
      cases st1 with
      | mk pc1 stk1 locs1 jh1 h1' =>
        simp only [hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp1
        rcases hp1 with ⟨rfl, rfl, rfl, rfl, rfl, hj1, hh1⟩
        have hf1 := Jvm.runJvmResFast_of_stepFastN umTcrLayer2Hooks 22 80
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog 0
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog _ _ _ _ _ hs1
        have hst1 := Jvm.runJvmResFast_invokeinterface_step umTcrLayer2Hooks (f := 57)
          (prog := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog) (pc := 28) (pc0 := 28)
          (rest := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog.drop 29)
          (umTcr_stepInvokeInterface_fn2 umTcrLayer2Disp 28 6 detFn [] locs1 {} {} hpProv hpEnd hLam40)
        have hm1 :
            (Jvm.runJvmResFast umTcrLayer2Hooks 80
                ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog 0
                ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog
                (umTcrInitState (umTcrArgsToSlots 0 [.ext detFn, .ext .composer, .i32 0]) hpProv {})).map
              (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
              some (.ext .unitObj, {}, hpEnd) := by
          rw [hf1, hj1, hh1, umTcr_ld_lam60100_drop28, hst1]
          exact umTcr_ld_lam60100_phase2 locs1 hpEnd
        rw [umTcr_runLayer3_lam60100]
        exact umTcrEvalVoid_of_map hm1
  have h1 := umTcr_ld_lam6010_phase1 s detailLabel
  cases hs : Jvm.stepFastN umTcrLayer3Hooks 38 120
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog 0
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog
      (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd2PaneArgs6010 detailLabel)) { theme := tr6010 }) with
  | none =>
    dsimp only [tr6010] at hs h1
    simp [hs] at h1
  | some p =>
    rcases p with ⟨rem, nextPc, midInstrs, stMid⟩
    cases stMid with
    | mk mpc mstk mlocs mjh mhp =>
      dsimp only [tr6010] at hs h1
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hJh, hHp⟩
      have hFast := Jvm.runJvmResFast_of_stepFastN umTcrLayer3Hooks 38 120
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog _ _ _ _ _ hs
      have hStep := Jvm.runJvmResFast_invokestatic_step umTcrLayer3Hooks (f := 81)
        (prog := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog) (pc := 44) (pc0 := 44)
        (rest := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog.drop 45)
        (umTcr_stepInvokeStatic_compLocalProvider_localBg umTcrLayer3Disp 44 48
          (.composableLambda umTcrLam60100Target [.ext detFn]) s.secondaryContainer
          [] mlocs {} {} hpPre hpEnd rfl hLam60100)
      have hMap :
          (Jvm.runJvmResFast umTcrLayer3Hooks 120
              ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog 0
              ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog
              (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd2PaneArgs6010 detailLabel)) { theme := tr6010 })).map
            (fun p => (p.1, p.2.heap)) =
            some (.ext .unitObj, hpEnd) := by
        rw [hFast, hJh, hHp, umTcr_ld_lam6010_drop44, hStep]
        exact umTcr_ld_lam6010_phase2 mlocs hpEnd
      cases hr : Jvm.runJvmResFast umTcrLayer3Hooks 120
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog 0
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog
          (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd2PaneArgs6010 detailLabel)) { theme := tr6010 }) with
      | none => simp [hr] at hMap
      | some q =>
        rcases q with ⟨rv, stDetail⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨rfl, hh⟩
        exact ⟨stDetail, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr,
          by simp [hh, hpEnd, hpProv],
          by simp [hh, hpEnd, hpProv, SoundThemeTrack.exitFrame, SoundThemeTrack.enterLocalBgSurface,
               SoundThemeTrack.enterOpaqueSurface, SoundThemeTrack.recordText]⟩

private theorem umTcr_listDetailPaneScaffold_twoPane_chain_exec
    (s : M3ColorSchemeModel)
    (hSurfOpaque : (composeColorToRgba s.surface).a = 255)
    (hSecOpaque : (composeColorToRgba s.secondaryContainer).a = 255)
    (listLabel detailLabel : String) (isDragged : Bool) :
    let txtList : SoundEmittedText :=
      { label := listLabel, bg := .m3OpaqueRole .surface s.surface,
        fgRole := some .onSurface, fgColor := s.onSurface,
        enabled := true, ancestorOpaque := true, fontSizeSp := 14, isBold := false }
    let txtDetail : SoundEmittedText :=
      { label := detailLabel, bg := .m3OpaqueRole .secondaryContainer s.secondaryContainer,
        fgRole := some .onSecondaryContainer, fgColor := s.onSecondaryContainer,
        enabled := true, ancestorOpaque := true, fontSizeSp := 14, isBold := false }
    ∃ stOuter args6 tr6 stMid argsList trList args6010 tr6010 stList stDetail,
      Jvm.runJvmRes umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        (umTcrInitState
          [(0, .i32 1), (1, .i32 1),
           (2, .ext (.runLabeledSwitch listLabel true true)),
           (3, .ext (.runLocalBgSurfaceLabeledSwitch detailLabel false true)),
           (4, .ext (.lambdaVal "onBack" [])),
           (5, .ext (.modifier [])),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := SoundThemeTrack.init s, isDragged := isDragged }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls = [(356, args6, tr6)] ∧
      Jvm.runJvmRes umTcrLdLam6Hooks 2200 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (umTcrInitState (umTcrArgsToSlots 0 args6)
          { theme := tr6, isDragged := isDragged }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.dividerHandleColor = some (if isDragged then s.onSurface else s.outline) ∧
      stMid.heap.dividerHandleRole = some (some (if isDragged then .onSurface else .outline)) ∧
      stMid.heap.deferredCalls = [(205, argsList, trList), (209, args6010, tr6010)] ∧
      Jvm.runJvmRes umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 argsList) { theme := trList }) =
        some (.ext .unitObj, stList) ∧
      Jvm.runJvmRes umTcrLayer3Hooks 120 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 args6010) { theme := tr6010 }) =
        some (.ext .unitObj, stDetail) ∧
      stDetail.heap.lastProvidedLocalBg = some (some .secondaryContainer, s.secondaryContainer) ∧
      stList.heap.theme.emittedTexts = [txtList] ∧
      stDetail.heap.theme.emittedTexts = [txtDetail] := by
  intro txtList txtDetail
  rcases umTcr_ld_2pane_stage1_outer s listLabel detailLabel isDragged with ⟨stOuter, hr1, hd1⟩
  rcases umTcr_ld_2pane_stage2_lam6 s listLabel detailLabel isDragged with ⟨stMid, hr2, hDivCol, hDivRole, hd2⟩
  rcases umTcr_ld_2pane_stage3a_list s listLabel with ⟨stList, hr3a, htList⟩
  rcases umTcr_ld_2pane_stage3b_detail s detailLabel with ⟨stDetail, hr3b, hProv, htDetail⟩
  exact ⟨stOuter, _, _, stMid, _, _, _, _, stList, stDetail, hr1, hd1, hr2, hDivCol, hDivRole, hd2,
    hr3a, hr3b,
    by simpa [umTcrLookupColorRole, beq_self_eq_true] using hProv,
    by simpa [txtList, hSurfOpaque] using htList,
    by simpa [txtDetail, umTcrLookupColorRole, umTcrSetLocalBg, SoundThemeTrack.init,
         SoundThemeTrack.enterLocalBgSurface, SoundThemeTrack.enterOpaqueSurface,
         SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, beq_self_eq_true,
         M3ColorSchemeModel.colorOfRole, m3ContentRoleFor, hSecOpaque] using htDetail⟩

theorem umTcr_listDetailPaneScaffold_twoPane_crossPlatform_roleSound
    (s : M3ColorSchemeModel)
    (hSurfOpaque : (composeColorToRgba s.surface).a = 255)
    (hSecOpaque : (composeColorToRgba s.secondaryContainer).a = 255)
    (listLabel detailLabel : String) (isDragged : Bool) :
    ∃ stOuter args6 tr6 stMid argsList trList args6010 tr6010 stList stDetail,
      Jvm.runJvmRes umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        (umTcrInitState
          [(0, .i32 1), (1, .i32 1),
           (2, .ext (.runLabeledSwitch listLabel true true)),
           (3, .ext (.runLocalBgSurfaceLabeledSwitch detailLabel false true)),
           (4, .ext (.lambdaVal "onBack" [])),
           (5, .ext (.modifier [])),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := SoundThemeTrack.init s, isDragged := isDragged }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls = [(356, args6, tr6)] ∧
      Jvm.runJvmRes umTcrLdLam6Hooks 2200 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (umTcrInitState (umTcrArgsToSlots 0 args6)
          { theme := tr6, isDragged := isDragged }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.dividerHandleColor = some (if isDragged then s.onSurface else s.outline) ∧
      stMid.heap.dividerHandleRole = some (some (if isDragged then .onSurface else .outline)) ∧
      stMid.heap.deferredCalls = [(205, argsList, trList), (209, args6010, tr6010)] ∧
      Jvm.runJvmRes umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 argsList) { theme := trList }) =
        some (.ext .unitObj, stList) ∧
      Jvm.runJvmRes umTcrLayer3Hooks 120 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 args6010) { theme := tr6010 }) =
        some (.ext .unitObj, stDetail) ∧
      stDetail.heap.lastProvidedLocalBg = some (some .secondaryContainer, s.secondaryContainer) ∧
      stList.heap.theme.allTextsRoleSound = true ∧
      stDetail.heap.theme.allTextsRoleSound = true := by
  rcases umTcr_listDetailPaneScaffold_twoPane_chain_exec s hSurfOpaque hSecOpaque listLabel detailLabel isDragged with
    ⟨stOuter, args6, tr6, stMid, argsList, trList, args6010, tr6010, stList, stDetail,
     hr1, hd1, hr2, hDivCol, hDivRole, hd2, hr3a, hr3b, hProv, htList, htDetail⟩
  refine ⟨stOuter, args6, tr6, stMid, argsList, trList, args6010, tr6010, stList, stDetail,
    hr1, hd1, hr2, hDivCol, hDivRole, hd2, hr3a, hr3b, hProv, ?_, ?_⟩
  · simp [SoundThemeTrack.allTextsRoleSound, htList, SoundEmittedText.roleSound,
      BgProvenance.role?, m3RoleCompatible, m3ContentRoleFor]
  · simp [SoundThemeTrack.allTextsRoleSound, htDetail, SoundEmittedText.roleSound,
      BgProvenance.role?, m3RoleCompatible, m3ContentRoleFor]

theorem umTcr_listDetailPaneScaffold_twoPane_desktop_wcagAA
    (darkTheme : Bool) (listLabel detailLabel : String) (isDragged : Bool) :
    let s := m3DefaultColorScheme darkTheme
    ∃ stOuter args6 tr6 stMid argsList trList args6010 tr6010 stList stDetail handleCol handleRole,
      Jvm.runJvmRes umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        (umTcrInitState
          [(0, .i32 1), (1, .i32 1),
           (2, .ext (.runLabeledSwitch listLabel true true)),
           (3, .ext (.runLocalBgSurfaceLabeledSwitch detailLabel false true)),
           (4, .ext (.lambdaVal "onBack" [])),
           (5, .ext (.modifier [])),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := SoundThemeTrack.init s, isDragged := isDragged }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls = [(356, args6, tr6)] ∧
      Jvm.runJvmRes umTcrLdLam6Hooks 2200 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (umTcrInitState (umTcrArgsToSlots 0 args6)
          { theme := tr6, isDragged := isDragged }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.dividerHandleColor = some handleCol ∧
      stMid.heap.dividerHandleRole = some (some handleRole) ∧
      stMid.heap.deferredCalls = [(205, argsList, trList), (209, args6010, tr6010)] ∧
      Jvm.runJvmRes umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 argsList) { theme := trList }) =
        some (.ext .unitObj, stList) ∧
      Jvm.runJvmRes umTcrLayer3Hooks 120 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 args6010) { theme := tr6010 }) =
        some (.ext .unitObj, stDetail) ∧
      stDetail.heap.lastProvidedLocalBg = some (some .secondaryContainer, s.secondaryContainer) ∧
      stList.heap.theme.allTextsRoleSound = true ∧
      stList.heap.theme.allTextsWcagAA = true ∧
      stDetail.heap.theme.allTextsRoleSound = true ∧
      stDetail.heap.theme.allTextsWcagAA = true ∧
      m3NonTextRoleCompatible .surface handleRole = true ∧
      wcag1411NonTextMeets (composeColorToRgba handleCol) (composeColorToRgba s.surface) = true := by
  intro s
  have hSurfOp := umTcr_m3Default_role_opaque darkTheme .surface
  have hSecOp := umTcr_m3Default_role_opaque darkTheme .secondaryContainer
  rcases umTcr_listDetailPaneScaffold_twoPane_chain_exec s hSurfOp hSecOp listLabel detailLabel isDragged with
    ⟨stOuter, args6, tr6, stMid, argsList, trList, args6010, tr6010, stList, stDetail,
     hr1, hd1, hr2, hDivCol, hDivRole, hd2, hr3a, hr3b, hProv, htList, htDetail⟩
  have hLst := umTcr_opaqueRole_roleSound_and_wcagAA darkTheme listLabel .surface .onSurface rfl 14 false
  have hDet := umTcr_opaqueRole_roleSound_and_wcagAA darkTheme detailLabel .secondaryContainer .onSecondaryContainer rfl 14 false
  refine ⟨stOuter, args6, tr6, stMid, argsList, trList, args6010, tr6010, stList, stDetail,
    (if isDragged then s.onSurface else s.outline),
    (if isDragged then .onSurface else .outline),
    hr1, hd1, hr2, hDivCol, hDivRole, hd2, hr3a, hr3b, hProv,
    by simpa [SoundThemeTrack.allTextsRoleSound, htList, M3ColorSchemeModel.colorOfRole] using hLst.1,
    by simpa [SoundThemeTrack.allTextsWcagAA, htList, M3ColorSchemeModel.colorOfRole] using hLst.2,
    by simpa [SoundThemeTrack.allTextsRoleSound, htDetail, M3ColorSchemeModel.colorOfRole] using hDet.1,
    by simpa [SoundThemeTrack.allTextsWcagAA, htDetail, M3ColorSchemeModel.colorOfRole] using hDet.2,
    by cases isDragged <;> rfl,
    by cases darkTheme <;> cases isDragged <;> decide⟩

private theorem umTcr_ld_1pane_stage1_list (s : M3ColorSchemeModel) (listLabel detailLabel : String) :
    ∃ stOuter,
      Jvm.runJvmRes umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        (umTcrInitState
          [(0, .i32 1), (1, .i32 0),
           (2, .ext (.runLabeledSwitch listLabel true true)),
           (3, .ext (.runLabeledSwitch detailLabel false true)),
           (4, .ext (.lambdaVal "onBack" [])), (5, .ext (.modifier [])),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := SoundThemeTrack.init s }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls =
        [(356, umTcrLd1PaneArgs6 true listLabel detailLabel, (SoundThemeTrack.init s).enterOpaqueSurface .surface)] := by
  have hMap := umTcr_ld_outer_10_map s (SoundThemeTrack.init s).frames false none #[] listLabel detailLabel
  rw [umTcrArgsToSlots_ld10, ← umTcrEmptyJvmHeap_eq] at hMap
  have hTrEq : ({ scheme := s, frames := (SoundThemeTrack.init s).frames, emittedTexts := [] } : SoundThemeTrack) =
      SoundThemeTrack.init s := rfl
  rw [hTrEq] at hMap
  cases hr : Jvm.runJvmResFast umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog 0
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
      (umTcrInitState
        [(0, .i32 1), (1, .i32 0),
         (2, .ext (.runLabeledSwitch listLabel true true)),
         (3, .ext (.runLabeledSwitch detailLabel false true)),
         (4, .ext (.lambdaVal "onBack" [])), (5, .ext (.modifier [])),
         (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
        { theme := SoundThemeTrack.init s }) with
  | none => simp [hr] at hMap
  | some q =>
    rcases q with ⟨rv, stOuter⟩
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
    rcases hMap with ⟨rfl, _, hh⟩
    exact ⟨stOuter, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, by simp [hh]⟩

private theorem umTcr_ld_1pane_stage1_detail_map (s : M3ColorSchemeModel) (listLabel detailLabel : String) :
    (Jvm.runJvmResFast umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog 0
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        (umTcrInitState
          [(0, .i32 0), (1, .i32 1),
           (2, .ext (.runLabeledSwitch listLabel true true)),
           (3, .ext (.runLabeledSwitch detailLabel false true)),
           (4, .ext (.lambdaVal "onBack" [])), (5, .ext (.modifier [])),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := SoundThemeTrack.init s })).map
      (fun p => (p.1, p.2.heap.deferredCalls)) =
      some (.unit,
        [(356, umTcrLd1PaneArgs6 false listLabel detailLabel, (SoundThemeTrack.init s).enterOpaqueSurface .surface)]) := by
  jvm_rfl

private theorem umTcr_ld_1pane_stage1_detail (s : M3ColorSchemeModel) (listLabel detailLabel : String) :
    ∃ stOuter,
      Jvm.runJvmRes umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        (umTcrInitState
          [(0, .i32 0), (1, .i32 1),
           (2, .ext (.runLabeledSwitch listLabel true true)),
           (3, .ext (.runLabeledSwitch detailLabel false true)),
           (4, .ext (.lambdaVal "onBack" [])), (5, .ext (.modifier [])),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := SoundThemeTrack.init s }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls =
        [(356, umTcrLd1PaneArgs6 false listLabel detailLabel, (SoundThemeTrack.init s).enterOpaqueSurface .surface)] := by
  have hMap := umTcr_ld_1pane_stage1_detail_map s listLabel detailLabel
  cases hr : Jvm.runJvmResFast umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog 0
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
      (umTcrInitState
        [(0, .i32 0), (1, .i32 1),
         (2, .ext (.runLabeledSwitch listLabel true true)),
         (3, .ext (.runLabeledSwitch detailLabel false true)),
         (4, .ext (.lambdaVal "onBack" [])), (5, .ext (.modifier [])),
         (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
        { theme := SoundThemeTrack.init s }) with
  | none => simp [hr] at hMap
  | some q =>
    rcases q with ⟨rv, stOuter⟩
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
    rcases hMap with ⟨rfl, hd⟩
    exact ⟨stOuter, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hd⟩

private theorem umTcr_ld_1pane_stage2_list (s : M3ColorSchemeModel) (listLabel detailLabel : String) :
    let tr6 := (SoundThemeTrack.init s).enterOpaqueSurface .surface
    ∃ stMid,
      Jvm.runJvmRes umTcrLayer2Hooks 400 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs6 true listLabel detailLabel)) { theme := tr6 }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.deferredCalls = [(238, umTcrLd1PaneArgs62 true listLabel detailLabel, tr6)] :=
  umTcr_ld_1pane_stage2_eval ((SoundThemeTrack.init s).enterOpaqueSurface .surface) true listLabel detailLabel

private theorem umTcr_ld_1pane_stage2_detail (s : M3ColorSchemeModel) (listLabel detailLabel : String) :
    let tr6 := (SoundThemeTrack.init s).enterOpaqueSurface .surface
    ∃ stMid,
      Jvm.runJvmRes umTcrLayer2Hooks 400 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs6 false listLabel detailLabel)) { theme := tr6 }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.deferredCalls = [(238, umTcrLd1PaneArgs62 false listLabel detailLabel, tr6)] :=
  umTcr_ld_1pane_stage2_eval ((SoundThemeTrack.init s).enterOpaqueSurface .surface) false listLabel detailLabel

private theorem umTcr_ld_1pane_stage3_list (s : M3ColorSchemeModel) (listLabel detailLabel : String) :
    let tr6 := (SoundThemeTrack.init s).enterOpaqueSurface .surface
    ∃ stInner,
      Jvm.runJvmRes umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs62 true listLabel detailLabel)) { theme := tr6 }) =
        some (.ext .unitObj, stInner) ∧
      stInner.heap.theme.emittedTexts =
        [ { label := listLabel
            bg := if (composeColorToRgba s.surface).a == 255 then
                    .m3OpaqueRole .surface s.surface
                  else .unverifiedManualBackground "translucent Surface color"
            fgRole := some .onSurface
            fgColor := s.onSurface
            enabled := true
            ancestorOpaque := true
            fontSizeSp := 14
            isBold := false } ] := by
  intro tr6
  rcases umTcr_ld_1pane_stage3_eval tr6 true listLabel detailLabel with ⟨stInner, hRun, hTexts⟩
  exact ⟨stInner, hRun,
    by simpa [tr6, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
         SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, m3ContentRoleFor, M3ColorSchemeModel.colorOfRole] using hTexts⟩

private theorem umTcr_ld_1pane_stage3_detail (s : M3ColorSchemeModel) (listLabel detailLabel : String) :
    let tr6 := (SoundThemeTrack.init s).enterOpaqueSurface .surface
    ∃ stInner,
      Jvm.runJvmRes umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
        (umTcrInitState (umTcrArgsToSlots 0 (umTcrLd1PaneArgs62 false listLabel detailLabel)) { theme := tr6 }) =
        some (.ext .unitObj, stInner) ∧
      stInner.heap.theme.emittedTexts =
        [ { label := detailLabel
            bg := if (composeColorToRgba s.surface).a == 255 then
                    .m3OpaqueRole .surface s.surface
                  else .unverifiedManualBackground "translucent Surface color"
            fgRole := some .onSurface
            fgColor := s.onSurface
            enabled := true
            ancestorOpaque := true
            fontSizeSp := 14
            isBold := false } ] := by
  intro tr6
  rcases umTcr_ld_1pane_stage3_eval tr6 false listLabel detailLabel with ⟨stInner, hRun, hTexts⟩
  exact ⟨stInner, hRun,
    by simpa [tr6, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
         SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, m3ContentRoleFor, M3ColorSchemeModel.colorOfRole] using hTexts⟩

private theorem umTcr_listDetailPaneScaffold_singlePane_chain_exec
    (s : M3ColorSchemeModel)
    (hSurfOpaque : (composeColorToRgba s.surface).a = 255)
    (showList : Bool) (listLabel detailLabel : String) :
    ∃ stOuter args6 tr6 stMid args62 tr62 stInner,
      Jvm.runJvmRes umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        (umTcrInitState
          [(0, .i32 (if showList then 1 else 0)),
           (1, .i32 (if showList then 0 else 1)),
           (2, .ext (.runLabeledSwitch listLabel true true)),
           (3, .ext (.runLabeledSwitch detailLabel false true)),
           (4, .ext (.lambdaVal "onBack" [])),
           (5, .ext (.modifier [])),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := SoundThemeTrack.init s }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls = [(356, args6, tr6)] ∧
      Jvm.runJvmRes umTcrLayer2Hooks 400 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (umTcrInitState (umTcrArgsToSlots 0 args6) { theme := tr6 }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.deferredCalls = [(238, args62, tr62)] ∧
      Jvm.runJvmRes umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
        (umTcrInitState (umTcrArgsToSlots 0 args62) { theme := tr62 }) =
        some (.ext .unitObj, stInner) ∧
      stInner.heap.theme.emittedTexts =
        [ { label := if showList then listLabel else detailLabel
            bg := .m3OpaqueRole .surface s.surface
            fgRole := some .onSurface
            fgColor := s.onSurface
            enabled := true
            ancestorOpaque := true
            fontSizeSp := 14
            isBold := false } ] := by
  cases showList
  · rcases umTcr_ld_1pane_stage1_detail s listLabel detailLabel with ⟨stO, hr1, hd1⟩
    rcases umTcr_ld_1pane_stage2_detail s listLabel detailLabel with ⟨stM, hr2, hd2⟩
    rcases umTcr_ld_1pane_stage3_detail s listLabel detailLabel with ⟨stI, hr3, ht3⟩
    exact ⟨stO, _, _, stM, _, _, stI, hr1, hd1, hr2, hd2, hr3, by simpa [hSurfOpaque] using ht3⟩
  · rcases umTcr_ld_1pane_stage1_list s listLabel detailLabel with ⟨stO, hr1, hd1⟩
    rcases umTcr_ld_1pane_stage2_list s listLabel detailLabel with ⟨stM, hr2, hd2⟩
    rcases umTcr_ld_1pane_stage3_list s listLabel detailLabel with ⟨stI, hr3, ht3⟩
    exact ⟨stO, _, _, stM, _, _, stI, hr1, hd1, hr2, hd2, hr3, by simpa [hSurfOpaque] using ht3⟩

theorem umTcr_listDetailPaneScaffold_singlePane_crossPlatform_and_desktop_wcagAA
    (showList : Bool) (listLabel detailLabel : String) :
    (∀ (s : M3ColorSchemeModel), (composeColorToRgba s.surface).a = 255 →
      ∃ stOuter args6 tr6 stMid args62 tr62 stInner,
        Jvm.runJvmRes umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
          (umTcrInitState
            [(0, .i32 (if showList then 1 else 0)),
             (1, .i32 (if showList then 0 else 1)),
             (2, .ext (.runLabeledSwitch listLabel true true)),
             (3, .ext (.runLabeledSwitch detailLabel false true)),
             (4, .ext (.lambdaVal "onBack" [])),
             (5, .ext (.modifier [])),
             (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
            { theme := SoundThemeTrack.init s }) =
          some (.unit, stOuter) ∧
        stOuter.heap.deferredCalls = [(356, args6, tr6)] ∧
        Jvm.runJvmRes umTcrLayer2Hooks 400 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
          (umTcrInitState (umTcrArgsToSlots 0 args6) { theme := tr6 }) =
          some (.ext .unitObj, stMid) ∧
        stMid.heap.deferredCalls = [(238, args62, tr62)] ∧
        Jvm.runJvmRes umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
          (umTcrInitState (umTcrArgsToSlots 0 args62) { theme := tr62 }) =
          some (.ext .unitObj, stInner) ∧
        stInner.heap.theme.allTextsRoleSound = true) ∧
    (∀ (darkTheme : Bool),
      ∃ stOuter args6 tr6 stMid args62 tr62 stInner,
        Jvm.runJvmRes umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
          (umTcrInitState
            [(0, .i32 (if showList then 1 else 0)),
             (1, .i32 (if showList then 0 else 1)),
             (2, .ext (.runLabeledSwitch listLabel true true)),
             (3, .ext (.runLabeledSwitch detailLabel false true)),
             (4, .ext (.lambdaVal "onBack" [])),
             (5, .ext (.modifier [])),
             (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
            { theme := SoundThemeTrack.init (m3DefaultColorScheme darkTheme) }) =
          some (.unit, stOuter) ∧
        stOuter.heap.deferredCalls = [(356, args6, tr6)] ∧
        Jvm.runJvmRes umTcrLayer2Hooks 400 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
          (umTcrInitState (umTcrArgsToSlots 0 args6) { theme := tr6 }) =
          some (.ext .unitObj, stMid) ∧
        stMid.heap.deferredCalls = [(238, args62, tr62)] ∧
        Jvm.runJvmRes umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
          (umTcrInitState (umTcrArgsToSlots 0 args62) { theme := tr62 }) =
          some (.ext .unitObj, stInner) ∧
        stInner.heap.theme.allTextsRoleSound = true ∧
        stInner.heap.theme.allTextsWcagAA = true) := by
  constructor
  · intro s hSurfOp
    rcases umTcr_listDetailPaneScaffold_singlePane_chain_exec s hSurfOp showList listLabel detailLabel with
      ⟨stOuter, args6, tr6, stMid, args62, tr62, stInner, hr1, hd1, hr2, hd2, hr3, hTexts⟩
    refine ⟨stOuter, args6, tr6, stMid, args62, tr62, stInner, hr1, hd1, hr2, hd2, hr3, ?_⟩
    simp [SoundThemeTrack.allTextsRoleSound, hTexts, SoundEmittedText.roleSound,
      BgProvenance.role?, m3RoleCompatible, m3ContentRoleFor]
  · intro darkTheme
    have hSurfOp := umTcr_m3Default_role_opaque darkTheme .surface
    rcases umTcr_listDetailPaneScaffold_singlePane_chain_exec (m3DefaultColorScheme darkTheme) hSurfOp
      showList listLabel detailLabel with
      ⟨stOuter, args6, tr6, stMid, args62, tr62, stInner, hr1, hd1, hr2, hd2, hr3, hTexts⟩
    have hOk := umTcr_opaqueRole_roleSound_and_wcagAA darkTheme
      (if showList then listLabel else detailLabel) .surface .onSurface rfl 14 false
    exact ⟨stOuter, args6, tr6, stMid, args62, tr62, stInner, hr1, hd1, hr2, hd2, hr3,
      by simpa [SoundThemeTrack.allTextsRoleSound, hTexts, M3ColorSchemeModel.colorOfRole] using hOk.1,
      by simpa [SoundThemeTrack.allTextsWcagAA, hTexts, M3ColorSchemeModel.colorOfRole] using hOk.2⟩

private theorem umTcr_graphicsLayer_alpha_exec
    (s : M3ColorSchemeModel) (label : String) (isOpaque : Bool) :
    let zeroF := Float32.ofBits 0
    let oneF := Float32.ofBits 1065353216
    let alphaF := if isOpaque then oneF else zeroF
    ∃ stGl stSw,
      Jvm.runJvmRes umTcrBaseHooks 80
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_14_0_prog
        (umTcrInitState
          [(0, .ext (.stateDp zeroF)), (1, .ext (.stateF32 alphaF)),
           (2, .ext (.stateF32 oneF)), (3, .ext (.stateF32 (Float32.ofBits 1056964608))),
           (4, .ext (.stateDp zeroF)), (5, .ext .graphicsLayerScope)]
          { theme := SoundThemeTrack.init s }) =
        some (.ext .unitObj, stGl) ∧
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 1), (2, .ext (.lambdaVal "onCheckedChange" [])),
           (3, .ext (.modifier [])), (4, .i32 1), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          stGl.heap) =
        some (.unit, stSw) ∧
      stSw.heap.theme.emittedTexts =
        [ { label := label
            bg := .m3OpaqueRole .surface s.surface
            fgRole := some .onSurface
            fgColor := s.onSurface
            enabled := true
            ancestorOpaque := isOpaque
            fontSizeSp := 14
            isBold := false } ] := by
  intro zeroF oneF alphaF
  have hGl :
      ∃ stGl,
        Jvm.runJvmRes umTcrBaseHooks 80
          ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_14_0_prog
          (umTcrInitState
            [(0, .ext (.stateDp zeroF)), (1, .ext (.stateF32 alphaF)),
             (2, .ext (.stateF32 oneF)), (3, .ext (.stateF32 (Float32.ofBits 1056964608))),
             (4, .ext (.stateDp zeroF)), (5, .ext .graphicsLayerScope)]
            { theme := SoundThemeTrack.init s }) =
          some (.ext .unitObj, stGl) ∧
        stGl.heap =
          { theme := (SoundThemeTrack.init s).enterAlphaModifier isOpaque
            graphicsLayerAlpha := some alphaF } := by
    cases isOpaque <;> jvm_prove
  rcases hGl with ⟨stGl, hRunGl, hHp⟩
  rcases umTcr_labeledSwitch_exec_clean ((SoundThemeTrack.init s).enterAlphaModifier isOpaque) (some alphaF) label true true with
    ⟨stSw, hRunSw, hTexts⟩
  rw [← hHp] at hRunSw
  exact ⟨stGl, stSw, hRunGl, hRunSw,
    by simpa [SoundThemeTrack.init, SoundThemeTrack.enterAlphaModifier, SoundThemeTrack.recordText,
         SoundThemeTrack.currentFrame] using hTexts⟩

theorem umTcr_listDetailPaneScaffold_graphicsLayer_twoSided_alpha
    (darkTheme : Bool) (label : String) :
    let s := m3DefaultColorScheme darkTheme
    let zeroF := Float32.ofBits 0
    let oneF := Float32.ofBits 1065353216
    (∃ stGl stSw,
      Jvm.runJvmRes umTcrBaseHooks 80
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_14_0_prog
        (umTcrInitState
          [(0, .ext (.stateDp zeroF)), (1, .ext (.stateF32 oneF)),
           (2, .ext (.stateF32 oneF)), (3, .ext (.stateF32 (Float32.ofBits 1056964608))),
           (4, .ext (.stateDp zeroF)), (5, .ext .graphicsLayerScope)]
          { theme := SoundThemeTrack.init s }) =
        some (.ext .unitObj, stGl) ∧
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 1), (2, .ext (.lambdaVal "onCheckedChange" [])),
           (3, .ext (.modifier [])), (4, .i32 1), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          stGl.heap) =
        some (.unit, stSw) ∧
      stSw.heap.theme.allTextsRoleSound = true ∧
      stSw.heap.theme.allTextsWcagAA = true) ∧
    (∃ stGl stSw,
      Jvm.runJvmRes umTcrBaseHooks 80
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_14_0_prog
        (umTcrInitState
          [(0, .ext (.stateDp zeroF)), (1, .ext (.stateF32 zeroF)),
           (2, .ext (.stateF32 oneF)), (3, .ext (.stateF32 (Float32.ofBits 1056964608))),
           (4, .ext (.stateDp zeroF)), (5, .ext .graphicsLayerScope)]
          { theme := SoundThemeTrack.init s }) =
        some (.ext .unitObj, stGl) ∧
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 1), (2, .ext (.lambdaVal "onCheckedChange" [])),
           (3, .ext (.modifier [])), (4, .i32 1), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          stGl.heap) =
        some (.unit, stSw) ∧
      stSw.heap.theme.allTextsRoleSound = false ∧
      stSw.heap.theme.allTextsWcagAA = false) := by
  intro s zeroF oneF
  rcases umTcr_graphicsLayer_alpha_exec s label true with ⟨stGl1, stSw1, hGl1, hSw1, hT1⟩
  rcases umTcr_graphicsLayer_alpha_exec s label false with ⟨stGl2, stSw2, hGl2, hSw2, hT2⟩
  have hOk := umTcr_opaqueRole_roleSound_and_wcagAA darkTheme label .surface .onSurface rfl 14 false
  exact
    ⟨⟨stGl1, stSw1, hGl1, hSw1,
      by simpa [SoundThemeTrack.allTextsRoleSound, hT1, M3ColorSchemeModel.colorOfRole] using hOk.1,
      by simpa [SoundThemeTrack.allTextsWcagAA, hT1, M3ColorSchemeModel.colorOfRole] using hOk.2⟩,
     ⟨stGl2, stSw2, hGl2, hSw2,
      by simp [SoundThemeTrack.allTextsRoleSound, hT2, SoundEmittedText.roleSound],
      by simp [SoundThemeTrack.allTextsWcagAA, hT2, SoundEmittedText.wcagAA]⟩⟩

/-! ### Section 4: Fail-Closed Negative Witnesses (Bytecode-Executed Anti-Bypass Proofs) -/

theorem umTcr_neg_missingSurface_fails (darkTheme : Bool) (label : String) :
    let s := m3DefaultColorScheme darkTheme
    ∃ endSt,
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 1), (2, .ext (.lambdaVal "onCheckedChange" [])),
           (3, .ext (.modifier [])), (4, .i32 1), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := { scheme := s, frames := [], emittedTexts := [] } }) =
        some (.unit, endSt) ∧
      endSt.heap.theme.allTextsRoleSound = false ∧
      endSt.heap.theme.allTextsWcagAA = false := by
  intro s
  rcases umTcr_labeledSwitch_exec_clean { scheme := s, frames := [], emittedTexts := [] } none label true true with
    ⟨endSt, hRun, hTexts⟩
  exact ⟨endSt, hRun,
    by simp [SoundThemeTrack.allTextsRoleSound, hTexts, SoundThemeTrack.recordText,
         SoundThemeTrack.currentFrame, SoundEmittedText.roleSound, BgProvenance.role?],
    by simp [SoundThemeTrack.allTextsWcagAA, hTexts, SoundThemeTrack.recordText,
         SoundThemeTrack.currentFrame, SoundEmittedText.wcagAA, BgProvenance.concreteRgba?]⟩

theorem umTcr_neg_drawBehind_taints (darkTheme : Bool) (label : String) :
    let s := m3DefaultColorScheme darkTheme
    ∃ endSt,
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 1), (2, .ext (.lambdaVal "onCheckedChange" [])),
           (3, .ext (.modifier [.drawTaint "drawBehind"])),
           (4, .i32 1), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := SoundThemeTrack.init s }) =
        some (.unit, endSt) ∧
      endSt.heap.theme.allTextsRoleSound = false ∧
      endSt.heap.theme.allTextsWcagAA = false := by
  intro s
  rcases umTcr_labeledSwitch_exec_oneMod (SoundThemeTrack.init s) (.drawTaint "drawBehind") label with
    ⟨endSt, hRun, hTexts⟩
  exact ⟨endSt, hRun,
    by simp [SoundThemeTrack.allTextsRoleSound, hTexts, umTcrApplyModOps, SoundThemeTrack.init,
         SoundThemeTrack.enterDrawModifier, SoundThemeTrack.recordText, SoundThemeTrack.exitFrame,
         SoundThemeTrack.currentFrame, SoundEmittedText.roleSound, BgProvenance.role?],
    by simp [SoundThemeTrack.allTextsWcagAA, hTexts, umTcrApplyModOps, SoundThemeTrack.init,
         SoundThemeTrack.enterDrawModifier, SoundThemeTrack.recordText, SoundThemeTrack.exitFrame,
         SoundThemeTrack.currentFrame, SoundEmittedText.wcagAA, BgProvenance.concreteRgba?]⟩

theorem umTcr_neg_modifierBackground_primary_fails (darkTheme : Bool) (label : String) :
    let s := m3DefaultColorScheme darkTheme
    ∃ endSt,
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 1), (2, .ext (.lambdaVal "onCheckedChange" [])),
           (3, .ext (.modifier [.background (some .primary) s.primary])),
           (4, .i32 1), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := SoundThemeTrack.init s }) =
        some (.unit, endSt) ∧
      endSt.heap.theme.allTextsRoleSound = false ∧
      endSt.heap.theme.allTextsWcagAA = false := by
  intro s
  rcases umTcr_labeledSwitch_exec_oneMod (SoundThemeTrack.init s) (.background (some .primary) s.primary) label with
    ⟨endSt, hRun, hTexts⟩
  have hBgOp : (composeColorToRgba s.primary).a = 255 := umTcr_m3Default_role_opaque darkTheme .primary
  have hFgOp : (composeColorToRgba s.onSurface).a = 255 := umTcr_m3Default_role_opaque darkTheme .onSurface
  have hFail : wcagAAMeets (composeColorToRgba s.onSurface) (composeColorToRgba s.primary) 14 false = false := by
    cases darkTheme <;> decide
  refine ⟨endSt, hRun, ?_, ?_⟩
  · simp [SoundThemeTrack.allTextsRoleSound, hTexts, umTcrApplyModOps, SoundThemeTrack.init,
      SoundThemeTrack.enterModifierBackground, SoundThemeTrack.recordText, SoundThemeTrack.exitFrame,
      SoundThemeTrack.currentFrame, hBgOp, SoundEmittedText.roleSound,
      BgProvenance.role?, m3RoleCompatible, m3ContentRoleFor, isM3SurfaceRole]
  · simp only [SoundThemeTrack.allTextsWcagAA, hTexts, umTcrApplyModOps, SoundThemeTrack.init,
      SoundThemeTrack.enterModifierBackground, SoundThemeTrack.recordText, SoundThemeTrack.exitFrame,
      SoundThemeTrack.currentFrame, hBgOp, beq_self_eq_true, ↓reduceIte,
      List.nil_append, List.all_cons, List.all_nil, Bool.and_true,
      SoundEmittedText.wcagAA, BgProvenance.concreteRgba?, hFgOp,
      Bool.not_true, Bool.false_eq_true, bne_self_eq_false]
    exact hFail

theorem umTcr_neg_nonOpaqueAlpha_taints (darkTheme : Bool) (label : String) :
    let s := m3DefaultColorScheme darkTheme
    ∃ endSt,
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 1), (2, .ext (.lambdaVal "onCheckedChange" [])),
           (3, .ext (.modifier [.alpha false])),
           (4, .i32 1), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := SoundThemeTrack.init s }) =
        some (.unit, endSt) ∧
      endSt.heap.theme.allTextsRoleSound = false ∧
      endSt.heap.theme.allTextsWcagAA = false := by
  intro s
  rcases umTcr_labeledSwitch_exec_oneMod (SoundThemeTrack.init s) (.alpha false) label with
    ⟨endSt, hRun, hTexts⟩
  exact ⟨endSt, hRun,
    by simp [SoundThemeTrack.allTextsRoleSound, hTexts, umTcrApplyModOps, SoundThemeTrack.enterAlphaModifier,
         SoundThemeTrack.recordText, SoundThemeTrack.exitFrame, SoundThemeTrack.currentFrame,
         SoundEmittedText.roleSound],
    by simp [SoundThemeTrack.allTextsWcagAA, hTexts, umTcrApplyModOps, SoundThemeTrack.enterAlphaModifier,
         SoundThemeTrack.recordText, SoundThemeTrack.exitFrame, SoundThemeTrack.currentFrame,
         SoundEmittedText.wcagAA]⟩

theorem umTcr_neg_boxDrawnSibling_and_opaqueOcclusion (darkTheme : Bool) (label : String) :
    let s := m3DefaultColorScheme darkTheme
    (∃ endStTainted,
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 1), (2, .ext (.lambdaVal "onCheckedChange" [])),
           (3, .ext (.modifier [])), (4, .i32 1), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := (SoundThemeTrack.init s).recordBoxDrawnSibling }) =
        some (.unit, endStTainted) ∧
      endStTainted.heap.theme.allTextsRoleSound = false ∧
      endStTainted.heap.theme.allTextsWcagAA = false) ∧
    (∃ endStOccluded,
      Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
        (umTcrInitState
          [(0, .str label), (1, .i32 1), (2, .ext (.lambdaVal "onCheckedChange" [])),
           (3, .ext (.modifier [])), (4, .i32 1), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := ((SoundThemeTrack.init s).recordBoxDrawnSibling).enterOpaqueSurface .secondaryContainer }) =
        some (.unit, endStOccluded) ∧
      endStOccluded.heap.theme.allTextsRoleSound = true ∧
      endStOccluded.heap.theme.allTextsWcagAA = true) := by
  intro s
  rcases umTcr_labeledSwitch_exec_clean ((SoundThemeTrack.init s).recordBoxDrawnSibling) none label true true with
    ⟨st1, hRun1, hT1⟩
  rcases umTcr_labeledSwitch_exec_clean (((SoundThemeTrack.init s).recordBoxDrawnSibling).enterOpaqueSurface .secondaryContainer) none label true true with
    ⟨st2, hRun2, hT2⟩
  have hSecOp : (composeColorToRgba s.secondaryContainer).a = 255 :=
    umTcr_m3Default_role_opaque darkTheme .secondaryContainer
  have hOk := umTcr_opaqueRole_roleSound_and_wcagAA darkTheme label .secondaryContainer .onSecondaryContainer rfl 14 false
  exact
    ⟨⟨st1, hRun1,
      by simp [SoundThemeTrack.allTextsRoleSound, hT1, SoundThemeTrack.init, SoundThemeTrack.recordBoxDrawnSibling,
           SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, SoundEmittedText.roleSound, BgProvenance.role?],
      by simp [SoundThemeTrack.allTextsWcagAA, hT1, SoundThemeTrack.init, SoundThemeTrack.recordBoxDrawnSibling,
           SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, SoundEmittedText.wcagAA, BgProvenance.concreteRgba?]⟩,
     ⟨st2, hRun2,
      by simpa [SoundThemeTrack.allTextsRoleSound, hT2, SoundThemeTrack.init, SoundThemeTrack.recordBoxDrawnSibling,
           SoundThemeTrack.enterOpaqueSurface, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame,
           m3ContentRoleFor, hSecOp, M3ColorSchemeModel.colorOfRole] using hOk.1,
      by simpa [SoundThemeTrack.allTextsWcagAA, hT2, SoundThemeTrack.init, SoundThemeTrack.recordBoxDrawnSibling,
           SoundThemeTrack.enterOpaqueSurface, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame,
           m3ContentRoleFor, hSecOp, M3ColorSchemeModel.colorOfRole] using hOk.2⟩⟩

theorem umTcr_neg_mismatchedRoles_rejected (darkTheme : Bool) :
    m3RoleCompatible .primary .onSurface = false ∧
    m3RoleCompatible .surface .onPrimary = false ∧
    m3RoleCompatible .secondaryContainer .onSurface = false ∧
    wcagAAMeets
      (composeColorToRgba (m3DefaultColorScheme darkTheme).onSurface)
      (composeColorToRgba (m3DefaultColorScheme darkTheme).primary)
      14 false = false := by
  exact ⟨rfl, rfl, rfl, by cases darkTheme <;> decide⟩

private theorem umTcr_stepInvokeStatic_surface_emptyMod
    (disp : UmTcrDispatcher) (pc : Nat) (defMask ch : UInt32) (contentFn : UmTcrExt)
    (border shElev shape : UmTcrVal) (tonalElev : Float32) (contentCol colorBits : UInt64)
    (rest : List UmTcrVal) (locs : Nat → UmTcrVal)
    (jh jh' : Jvm.JvmHeap UmTcrExt) (hp hp' : UmTcrHeap)
    {desc : String} (hDesc : desc = umTcrSurfaceDesc)
    (trSurf : SoundThemeTrack)
    (hTrSurf :
      let contentRoleSpec : Option (Option M3ColorRole) :=
        if (defMask &&& 8) != 0 then some none
        else match umTcrLookupColorRole hp.fetchedColorRoles contentCol with
          | some cRole => some (some cRole)
          | none => none
      let tonalAlpha? : Option Nat :=
        if (defMask &&& 16) != 0 then some 0
        else umTcrTonalElevAlpha? tonalElev
      (match contentRoleSpec, tonalAlpha? with
      | some cOverride?, some 0 =>
        if (defMask &&& 4) != 0 then hp.theme.enterOpaqueSurface .surface cOverride?
        else match umTcrLookupColorRole hp.fetchedColorRoles colorBits with
          | some r => hp.theme.enterOpaqueSurface r cOverride?
          | none => hp.theme.enterDrawModifier "non-M3 Surface color"
      | some cOverride?, some a =>
        let bgRole? : Option M3ColorRole :=
          if (defMask &&& 4) != 0 then some M3ColorRole.surface
          else umTcrLookupColorRole hp.fetchedColorRoles colorBits
        match bgRole? with
        | some M3ColorRole.surface =>
          let trTonal := hp.theme.enterTonalSurface a
          match cOverride? with
          | none => trTonal
          | some cRole =>
            match trTonal.frames with
            | f :: fRest =>
              { trTonal with frames :=
                  { f with contentRole := cRole, contentColor := trTonal.scheme.colorOfRole cRole } :: fRest }
            | [] => trTonal
        | some _ => hp.theme.enterDrawModifier "non-surface Surface with tonalElevation"
        | none => hp.theme.enterDrawModifier "non-M3 Surface color"
      | none, _ => hp.theme.enterDrawModifier "non-M3 explicit Surface contentColor"
      | _, none => hp.theme.enterDrawModifier "excessive/unverified Surface tonalElevation") = trSurf)
    (hContent : disp.runComposableFn contentFn [.ext .composer, .i32 0] jh
      { hp with theme := { trSurf with scheme := hp.theme.scheme } } = some (jh', hp')) :
    (umTcrMkHooks disp).stepInvokeStatic
      ⟨pc, .i32 defMask :: .i32 ch :: .ext .composer :: .ext contentFn :: border :: shElev ::
           .f32 tonalElev :: .i64 contentCol :: .i64 colorBits :: shape :: .ext (.modifier []) :: rest,
        locs, jh, hp⟩
      "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" desc =
      .inl (some ⟨pc + 1, rest, locs, jh',
        { hp' with theme := { hp'.theme.exitFrame with scheme := hp.theme.scheme } }⟩) := by
  change (if (desc == umTcrSurfaceDesc) = true then
      let contentRoleSpec : Option (Option M3ColorRole) :=
        if (defMask &&& 8) != 0 then some none
        else match umTcrLookupColorRole hp.fetchedColorRoles contentCol with
          | some cRole => some (some cRole)
          | none => none
      let tonalAlpha? : Option Nat :=
        if (defMask &&& 16) != 0 then some 0
        else umTcrTonalElevAlpha? tonalElev
      let trS :=
        match contentRoleSpec, tonalAlpha? with
        | some cOverride?, some 0 =>
          if (defMask &&& 4) != 0 then hp.theme.enterOpaqueSurface .surface cOverride?
          else match umTcrLookupColorRole hp.fetchedColorRoles colorBits with
            | some r => hp.theme.enterOpaqueSurface r cOverride?
            | none => hp.theme.enterDrawModifier "non-M3 Surface color"
        | some cOverride?, some a =>
          let bgRole? : Option M3ColorRole :=
            if (defMask &&& 4) != 0 then some M3ColorRole.surface
            else umTcrLookupColorRole hp.fetchedColorRoles colorBits
          match bgRole? with
          | some M3ColorRole.surface =>
            let trTonal := hp.theme.enterTonalSurface a
            match cOverride? with
            | none => trTonal
            | some cRole =>
              match trTonal.frames with
              | f :: fRest =>
                { trTonal with frames :=
                    { f with contentRole := cRole, contentColor := trTonal.scheme.colorOfRole cRole } :: fRest }
              | [] => trTonal
          | some _ => hp.theme.enterDrawModifier "non-surface Surface with tonalElevation"
          | none => hp.theme.enterDrawModifier "non-M3 Surface color"
        | none, _ => hp.theme.enterDrawModifier "non-M3 explicit Surface contentColor"
        | _, none => hp.theme.enterDrawModifier "excessive/unverified Surface tonalElevation"
      let hp0 := { hp with theme := { trS with scheme := hp.theme.scheme } }
      match disp.runComposableFn contentFn [.ext .composer, .i32 0] jh hp0 with
      | some (jh1, hp1) =>
        Sum.inl (some (⟨pc + 1, rest, locs, jh1,
          { hp1 with theme := { hp1.theme.exitFrame with scheme := hp.theme.scheme } }⟩ : UmTcrState))
      | none => Sum.inr none
    else Sum.inr none) = _
  rw [hDesc, beq_self_eq_true]
  dsimp only at hTrSurf ⊢
  rw [hTrSurf, hContent]
  rfl

/-- Fail-closed negative witness for `Surface-T9BRK9s` (`defMask &&& 8 == 0`, explicit `contentColor`):
    1. `Surface(color = secondaryContainer, contentColor = primary)` actively fails `allTextsRoleSound`.
    2. `Surface(color = secondaryContainer, contentColor = onPrimary)` actively fails BOTH
       `allTextsRoleSound` AND exact `allTextsWcagAA` (1.29:1 Light / 1.41:1 Dark).
    3. `Surface(color = secondaryContainer, contentColor = 0xFF888888)` (raw non-M3 color)
       actively fails BOTH `allTextsRoleSound` AND exact `allTextsWcagAA`. -/
theorem umTcr_neg_surface_explicitMismatchedContentColor_fails
    (darkTheme : Bool) (label : String) :
    let s := m3DefaultColorScheme darkTheme
    let surfDesc :=
      "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"
    let mkSurfState (contentCol : UInt64) (fetched : List (UInt64 × M3ColorRole)) : UmTcrState :=
      { pc := 0
        stack :=
          [ .i32 112, .i32 0, .ext .composer, .ext (.runLabeledSwitch label true true),
            .null, .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0),
            .i64 contentCol, .i64 s.secondaryContainer, .null, .ext (.modifier []) ]
        locals := fun _ => .i32 0
        jvmHeap := {}
        heap := { theme := SoundThemeTrack.init s, fetchedColorRoles := fetched } }
    (∃ st1,
      umTcrLayer1Hooks.stepInvokeStatic
        (mkSurfState s.primary [(s.secondaryContainer, .secondaryContainer), (s.primary, .primary)])
        "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" surfDesc = .inl (some st1) ∧
      st1.heap.theme.allTextsRoleSound = false) ∧
    (∃ st2,
      umTcrLayer1Hooks.stepInvokeStatic
        (mkSurfState s.onPrimary [(s.secondaryContainer, .secondaryContainer), (s.onPrimary, .onPrimary)])
        "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" surfDesc = .inl (some st2) ∧
      st2.heap.theme.allTextsRoleSound = false ∧
      st2.heap.theme.allTextsWcagAA = false) ∧
    (∃ st3,
      umTcrLayer1Hooks.stepInvokeStatic
        (mkSurfState 0xFF88888800000000 [(s.secondaryContainer, .secondaryContainer)])
        "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" surfDesc = .inl (some st3) ∧
      st3.heap.theme.allTextsRoleSound = false ∧
      st3.heap.theme.allTextsWcagAA = false) := by
  intro s surfDesc mkSurfState
  have h1 :
      ∃ st1,
        umTcrLayer1Hooks.stepInvokeStatic
          (mkSurfState s.primary [(s.secondaryContainer, .secondaryContainer), (s.primary, .primary)])
          "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" surfDesc = .inl (some st1) ∧
        st1.heap.theme.emittedTexts =
          [ { label := label
              bg := .m3OpaqueRole .secondaryContainer s.secondaryContainer
              fgRole := some .primary
              fgColor := s.primary
              enabled := true
              ancestorOpaque := true
              fontSizeSp := 14
              isBold := false } ] := by
    let f1 := [(s.secondaryContainer, M3ColorRole.secondaryContainer), (s.primary, M3ColorRole.primary)]
    let trS1 := (SoundThemeTrack.init s).enterOpaqueSurface .secondaryContainer (some .primary)
    let hpIn1 : UmTcrHeap := { theme := { trS1 with scheme := s }, fetchedColorRoles := f1 }
    let hpOut1 : UmTcrHeap := { hpIn1 with theme := hpIn1.theme.recordText label none none true 14 false }
    have hSurf := umTcr_stepInvokeStatic_surface_emptyMod umTcrLayer1Disp 0 112 0
      (.runLabeledSwitch label true true) .null (.f32 (Float32.ofBits 0)) .null (Float32.ofBits 0)
      s.primary s.secondaryContainer [] (fun _ => .i32 0) {} {}
      { theme := SoundThemeTrack.init s, fetchedColorRoles := f1 } hpOut1 (desc := surfDesc) rfl trS1
      (by cases darkTheme <;> rfl)
      (by rw [umTcrLayer1Disp_run]; exact umTcr_runLabeledSwitch_eval_empty hpIn1 label true true)
    have hSecOp : (composeColorToRgba s.secondaryContainer).a = 255 :=
      umTcr_m3Default_role_opaque darkTheme .secondaryContainer
    refine ⟨_, hSurf, ?_⟩
    simp [hpOut1, hpIn1, trS1, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
      SoundThemeTrack.recordText, SoundThemeTrack.exitFrame, SoundThemeTrack.currentFrame,
      M3ColorSchemeModel.colorOfRole, hSecOp]
  have h2 :
      ∃ st2,
        umTcrLayer1Hooks.stepInvokeStatic
          (mkSurfState s.onPrimary [(s.secondaryContainer, .secondaryContainer), (s.onPrimary, .onPrimary)])
          "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" surfDesc = .inl (some st2) ∧
        st2.heap.theme.emittedTexts =
          [ { label := label
              bg := .m3OpaqueRole .secondaryContainer s.secondaryContainer
              fgRole := some .onPrimary
              fgColor := s.onPrimary
              enabled := true
              ancestorOpaque := true
              fontSizeSp := 14
              isBold := false } ] := by
    let f2 := [(s.secondaryContainer, M3ColorRole.secondaryContainer), (s.onPrimary, M3ColorRole.onPrimary)]
    let trS2 := (SoundThemeTrack.init s).enterOpaqueSurface .secondaryContainer (some .onPrimary)
    let hpIn2 : UmTcrHeap := { theme := { trS2 with scheme := s }, fetchedColorRoles := f2 }
    let hpOut2 : UmTcrHeap := { hpIn2 with theme := hpIn2.theme.recordText label none none true 14 false }
    have hSurf := umTcr_stepInvokeStatic_surface_emptyMod umTcrLayer1Disp 0 112 0
      (.runLabeledSwitch label true true) .null (.f32 (Float32.ofBits 0)) .null (Float32.ofBits 0)
      s.onPrimary s.secondaryContainer [] (fun _ => .i32 0) {} {}
      { theme := SoundThemeTrack.init s, fetchedColorRoles := f2 } hpOut2 (desc := surfDesc) rfl trS2
      (by cases darkTheme <;> rfl)
      (by rw [umTcrLayer1Disp_run]; exact umTcr_runLabeledSwitch_eval_empty hpIn2 label true true)
    have hSecOp : (composeColorToRgba s.secondaryContainer).a = 255 :=
      umTcr_m3Default_role_opaque darkTheme .secondaryContainer
    refine ⟨_, hSurf, ?_⟩
    simp [hpOut2, hpIn2, trS2, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
      SoundThemeTrack.recordText, SoundThemeTrack.exitFrame, SoundThemeTrack.currentFrame,
      M3ColorSchemeModel.colorOfRole, hSecOp]
  have h3 :
      ∃ st3,
        umTcrLayer1Hooks.stepInvokeStatic
          (mkSurfState 0xFF88888800000000 [(s.secondaryContainer, .secondaryContainer)])
          "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" surfDesc = .inl (some st3) ∧
        st3.heap.theme.emittedTexts =
          [ { label := label
              bg := .unverifiedManualBackground "non-M3 explicit Surface contentColor"
              fgRole := some .onSurface
              fgColor := s.onSurface
              enabled := true
              ancestorOpaque := true
              fontSizeSp := 14
              isBold := false } ] := by
    let f3 := [(s.secondaryContainer, M3ColorRole.secondaryContainer)]
    let trS3 := (SoundThemeTrack.init s).enterDrawModifier "non-M3 explicit Surface contentColor"
    let hpIn3 : UmTcrHeap := { theme := { trS3 with scheme := s }, fetchedColorRoles := f3 }
    let hpOut3 : UmTcrHeap := { hpIn3 with theme := hpIn3.theme.recordText label none none true 14 false }
    have hSurf := umTcr_stepInvokeStatic_surface_emptyMod umTcrLayer1Disp 0 112 0
      (.runLabeledSwitch label true true) .null (.f32 (Float32.ofBits 0)) .null (Float32.ofBits 0)
      0xFF88888800000000 s.secondaryContainer [] (fun _ => .i32 0) {} {}
      { theme := SoundThemeTrack.init s, fetchedColorRoles := f3 } hpOut3 (desc := surfDesc) rfl trS3
      (by cases darkTheme <;> rfl)
      (by rw [umTcrLayer1Disp_run]; exact umTcr_runLabeledSwitch_eval_empty hpIn3 label true true)
    refine ⟨_, hSurf, ?_⟩
    cases darkTheme <;> rfl
  rcases h1 with ⟨st1, hr1, ht1⟩
  rcases h2 with ⟨st2, hr2, ht2⟩
  rcases h3 with ⟨st3, hr3, ht3⟩
  have hBgOp : (composeColorToRgba s.secondaryContainer).a = 255 :=
    umTcr_m3Default_role_opaque darkTheme .secondaryContainer
  have hOnPOp : (composeColorToRgba s.onPrimary).a = 255 :=
    umTcr_m3Default_role_opaque darkTheme .onPrimary
  have hFailOnP :
      wcagAAMeets (composeColorToRgba s.onPrimary) (composeColorToRgba s.secondaryContainer) 14 false = false := by
    cases darkTheme <;> decide
  refine ⟨⟨st1, hr1, ?_⟩, ⟨st2, hr2, ?_, ?_⟩, ⟨st3, hr3, ?_, ?_⟩⟩
  · simp [SoundThemeTrack.allTextsRoleSound, ht1, SoundEmittedText.roleSound, BgProvenance.role?,
      m3RoleCompatible, m3ContentRoleFor, isM3SurfaceRole]
  · simp [SoundThemeTrack.allTextsRoleSound, ht2, SoundEmittedText.roleSound, BgProvenance.role?,
      m3RoleCompatible, m3ContentRoleFor, isM3SurfaceRole]
  · simp only [SoundThemeTrack.allTextsWcagAA, ht2, List.all_cons, List.all_nil, Bool.and_true,
      SoundEmittedText.wcagAA, BgProvenance.concreteRgba?, hBgOp, hOnPOp,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, bne_self_eq_false]
    exact hFailOnP
  · simp [SoundThemeTrack.allTextsRoleSound, ht3, SoundEmittedText.roleSound, BgProvenance.role?]
  · simp [SoundThemeTrack.allTextsWcagAA, ht3, SoundEmittedText.wcagAA, BgProvenance.concreteRgba?]

/-- Fail-closed negative witness for `Surface-T9BRK9s` (`defMask &&& 16 == 0`, explicit excessive
    `tonalElevation = 1000.dp`): passing an unverified/excessive `tonalElevation` taints the
    surface frame so descendant `LabeledSwitch` text fails BOTH `allTextsRoleSound` and `allTextsWcagAA`. -/
theorem umTcr_neg_surface_excessiveTonalElevation_fails
    (darkTheme : Bool) (label : String) :
    let s := m3DefaultColorScheme darkTheme
    let surfDesc :=
      "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"
    let st0 : UmTcrState :=
      { pc := 0
        stack :=
          [ .i32 110, .i32 0, .ext .composer, .ext (.runLabeledSwitch label true true),
            .null, .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 1148846080),
            .i64 0, .i64 0, .null, .ext (.modifier []) ]
        locals := fun _ => .i32 0
        jvmHeap := {}
        heap := { theme := SoundThemeTrack.init s } }
    ∃ st1,
      umTcrLayer1Hooks.stepInvokeStatic st0
        "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" surfDesc = .inl (some st1) ∧
      st1.heap.theme.allTextsRoleSound = false ∧
      st1.heap.theme.allTextsWcagAA = false := by
  intro s surfDesc st0
  let trS := (SoundThemeTrack.init s).enterDrawModifier "excessive/unverified Surface tonalElevation"
  let hpIn : UmTcrHeap := { theme := { trS with scheme := s } }
  let hpOut : UmTcrHeap := { hpIn with theme := hpIn.theme.recordText label none none true 14 false }
  have hSurf := umTcr_stepInvokeStatic_surface_emptyMod umTcrLayer1Disp 0 110 0
    (.runLabeledSwitch label true true) .null (.f32 (Float32.ofBits 0)) .null (Float32.ofBits 1148846080)
    0 0 [] (fun _ => .i32 0) {} {} { theme := SoundThemeTrack.init s } hpOut (desc := surfDesc) rfl trS
    (by cases darkTheme <;> rfl)
    (by rw [umTcrLayer1Disp_run]; exact umTcr_runLabeledSwitch_eval_empty hpIn label true true)
  have ht1 :
      hpOut.theme.exitFrame.emittedTexts =
        [ { label := label
            bg := .unverifiedManualBackground "excessive/unverified Surface tonalElevation"
            fgRole := some .onSurface
            fgColor := s.onSurface
            enabled := true
            ancestorOpaque := true
            fontSizeSp := 14
            isBold := false } ] := by
    cases darkTheme <;> rfl
  exact ⟨_, hSurf,
    by simp [SoundThemeTrack.allTextsRoleSound, ht1, SoundEmittedText.roleSound, BgProvenance.role?],
    by simp [SoundThemeTrack.allTextsWcagAA, ht1, SoundEmittedText.wcagAA, BgProvenance.concreteRgba?]⟩

theorem umTcr_enabled_vs_disabled_scoping (darkTheme : Bool) (label : String) :
    let s := m3DefaultColorScheme darkTheme
    let mkTxt (en : Bool) : SoundEmittedText :=
      { label := label
        bg := .m3OpaqueRole .primary s.primary
        fgRole := some .onSurface
        fgColor := s.onSurface
        enabled := en
        ancestorOpaque := true
        fontSizeSp := 14
        isBold := false }
    (mkTxt true).roleSound = false ∧
    (mkTxt true).wcagAA = false ∧
    (mkTxt false).roleSound = true ∧
    (mkTxt false).wcagAA = true ∧
    wcagContrastExactMeets (composeColorToRgba s.onSurface) (composeColorToRgba s.primary) 45 10 = false := by
  intro s mkTxt
  have hBgOp : (composeColorToRgba s.primary).a = 255 := umTcr_m3Default_role_opaque darkTheme .primary
  have hFgOp : (composeColorToRgba s.onSurface).a = 255 := umTcr_m3Default_role_opaque darkTheme .onSurface
  have hFail : wcagAAMeets (composeColorToRgba s.onSurface) (composeColorToRgba s.primary) 14 false = false := by
    cases darkTheme <;> decide
  refine ⟨rfl, ?_, rfl, rfl, by cases darkTheme <;> decide⟩
  simp only [mkTxt, SoundEmittedText.wcagAA, BgProvenance.concreteRgba?, hBgOp, hFgOp,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, bne_self_eq_false]
  exact hFail

/-! ### Section 5: Master Wave 7B Theorem & Concrete Non-Trivial Witness -/

theorem uiMobile_wave7b_master_theme_contrast_and_roles
    (darkTheme : Bool) (label placeholder : String) (a : Nat) (ha : a ≤ 39) :
    (∃ stTheme args6 tr6 stMid args62 tr62 stInner,
      Jvm.runJvmRes umTcrLayer3Hooks 300 ThemeKt_ComposeLifeTheme_1_prog
        (umTcrInitState
          [(0, .i32 (if darkTheme then 1 else 0)),
           (1, .ext (.runListDetailPaneScaffoldSinglePane label placeholder)),
           (2, .ext .composer), (3, .i32 0)]
          { localThemeApplied := false }) =
        some (.unit, stTheme) ∧
      stTheme.heap.installedScheme = some (m3DefaultColorScheme darkTheme) ∧
      stTheme.heap.localThemeApplied = true ∧
      stTheme.heap.deferredCalls = [(356, args6, tr6)] ∧
      Jvm.runJvmRes umTcrLayer2Hooks 400 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (umTcrInitState (umTcrArgsToSlots 0 args6) { theme := tr6 }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.deferredCalls = [(238, args62, tr62)] ∧
      Jvm.runJvmRes umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
        (umTcrInitState (umTcrArgsToSlots 0 args62) { theme := tr62 }) =
        some (.ext .unitObj, stInner) ∧
      stInner.heap.theme.allTextsRoleSound = true ∧
      stInner.heap.theme.allTextsWcagAA = true) ∧
    (∃ stOuter trLbl trOv stLbl stOv,
      Jvm.runJvmRes umTcrSliderHooks 1600 LabeledSliderKt_LabeledSlider_1_prog
        (umTcrInitState (umTcrLabeledSliderSlots label (Float32.ofBits 1056964608) (Float32.ofBits 0) (Float32.ofBits 1065353216) true)
          { theme := umTcrTrackOnTonalSurface (m3DefaultColorScheme darkTheme) a }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls =
        [(171, [.str label, .ext .composer, .i32 4], trLbl),
         (21, [.ext .composer, .i32 4], trOv)] ∧
      Jvm.runJvmRes umTcrBaseHooks 100 LabeledSliderKt_LabeledSlider_lambda_4_prog
        (umTcrInitState [(0, .str label), (1, .ext .composer), (2, .i32 4)] { theme := trLbl }) =
        some (.ext .unitObj, stLbl) ∧
      Jvm.runJvmRes umTcrBaseHooks 80
        ComposableSingletons_LabeledSliderKt__get_lambda_1992538633__lambda_0_prog
        (umTcrInitState [(0, .ext .composer), (1, .i32 4)] { theme := trOv }) =
        some (.ext .unitObj, stOv) ∧
      stLbl.heap.theme.allTextsRoleSound = true ∧
      stLbl.heap.theme.allTextsWcagAA = true ∧
      stOv.heap.theme.allTextsWcagAA = true) ∧
    (∀ isError : Bool, ∃ endSt,
      Jvm.runJvmRes umTcrLayer1Hooks 300 EditableSliderKt_EditableSlider_lambda_3_prog
        (umTcrInitState (umTcrEditableSliderLam3Slots label placeholder isError)
          { theme := SoundThemeTrack.init (m3DefaultColorScheme darkTheme) }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.theme.allTextsWcagAA = true) ∧
    (∃ stOuter tr42 args44 tr44 tr45 stLbl stMid args4401 tr4401 stItems stCur,
      Jvm.runJvmRes umTcrLayer1Hooks 1200 TextFieldDropdownKt_TextFieldDropdown_prog
        (umTcrInitState (umTcrDropdownSlots label ⟨placeholder⟩ ⟨"Opt A"⟩ ⟨"Opt B"⟩)
          { theme := umTcrTrackOnTonalSurface (m3DefaultColorScheme darkTheme) a, dropdownExpanded := true }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls =
        [(229, [.str label, .ext .composer, .i32 0], tr42),
         (345, args44, tr44),
         (181, [.str placeholder, .ext .composer, .i32 0], tr45)] ∧
      Jvm.runJvmRes umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog
        (umTcrInitState [(0, .str label), (1, .ext .unitObj), (2, .ext .composer), (3, .i32 0)]
          { theme := tr42 }) =
        some (.ext .unitObj, stLbl) ∧
      Jvm.runJvmRes umTcrLayer1Hooks 400 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
        (umTcrInitState (umTcrArgsToSlots 0 args44)
          { theme := tr44, dropdownExpanded := true }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.deferredCalls = [(331, args4401, tr4401)] ∧
      Jvm.runJvmRes umTcrLayer1Hooks 300 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
        (umTcrInitState (umTcrArgsToSlots 0 args4401)
          { theme := tr4401, dropdownExpanded := true }) =
        some (.ext .unitObj, stItems) ∧
      Jvm.runJvmRes umTcrBaseHooks 100 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog
        (umTcrInitState [(0, .str placeholder), (1, .ext .composer), (2, .i32 0)]
          { theme := tr45 }) =
        some (.ext .unitObj, stCur) ∧
      stLbl.heap.theme.allTextsRoleSound = true ∧ stLbl.heap.theme.allTextsWcagAA = true ∧
      stItems.heap.theme.allTextsRoleSound = true ∧ stItems.heap.theme.allTextsWcagAA = true ∧
      stCur.heap.theme.allTextsRoleSound = true ∧ stCur.heap.theme.allTextsWcagAA = true) ∧
    (∃ stOuter args6 tr6 stMid argsList trList args6010 tr6010 stList stDetail handleCol handleRole,
      Jvm.runJvmRes umTcrLayer1Hooks 700 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        (umTcrInitState
          [(0, .i32 1), (1, .i32 1),
           (2, .ext (.runLabeledSwitch label true true)),
           (3, .ext (.runLocalBgSurfaceLabeledSwitch placeholder false true)),
           (4, .ext (.lambdaVal "onBack" [])),
           (5, .ext (.modifier [])),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { theme := SoundThemeTrack.init (m3DefaultColorScheme darkTheme), isDragged := false }) =
        some (.unit, stOuter) ∧
      stOuter.heap.deferredCalls = [(356, args6, tr6)] ∧
      Jvm.runJvmRes umTcrLdLam6Hooks 2200 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (umTcrInitState (umTcrArgsToSlots 0 args6)
          { theme := tr6, isDragged := false }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.dividerHandleColor = some handleCol ∧
      stMid.heap.dividerHandleRole = some (some handleRole) ∧
      stMid.heap.deferredCalls = [(205, argsList, trList), (209, args6010, tr6010)] ∧
      Jvm.runJvmRes umTcrLayer1Hooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 argsList) { theme := trList }) =
        some (.ext .unitObj, stList) ∧
      Jvm.runJvmRes umTcrLayer3Hooks 120 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog
        (umTcrInitState (umTcrArgsToSlots 0 args6010) { theme := tr6010 }) =
        some (.ext .unitObj, stDetail) ∧
      stDetail.heap.lastProvidedLocalBg =
        some (some .secondaryContainer, (m3DefaultColorScheme darkTheme).secondaryContainer) ∧
      stList.heap.theme.allTextsRoleSound = true ∧
      stList.heap.theme.allTextsWcagAA = true ∧
      stDetail.heap.theme.allTextsRoleSound = true ∧
      stDetail.heap.theme.allTextsWcagAA = true ∧
      wcag1411NonTextMeets (composeColorToRgba handleCol)
        (composeColorToRgba (m3DefaultColorScheme darkTheme).surface) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact umTcr_composeLifeTheme_endToEnd_wcagAA darkTheme label placeholder
  · exact (umTcr_labeledSlider_desktop_wcagAA darkTheme label
      (Float32.ofBits 1056964608) (Float32.ofBits 0) (Float32.ofBits 1065353216) true
      .surface .onSurface rfl a ha).2
  · intro isError
    rcases umTcr_editableSlider_desktop_wcagAA darkTheme label placeholder isError with ⟨st, h1, _, h2, _⟩
    exact ⟨st, h1, h2⟩
  · exact (umTcr_textFieldDropdown_desktop_wcagAA darkTheme label ⟨placeholder⟩ ⟨"Opt A"⟩ ⟨"Opt B"⟩ a ha).2
  · rcases umTcr_listDetailPaneScaffold_twoPane_desktop_wcagAA darkTheme label placeholder false with
      ⟨stO, a6, t6, stM, aL, tL, a60, t60, stL, stD, hc, hr,
       h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, h15⟩
    exact ⟨stO, a6, t6, stM, aL, tL, a60, t60, stL, stD, hc, hr,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h15⟩

theorem uiMobile_wave7b_concrete_witness :
    (∀ darkTheme : Bool,
      ∃ stTheme args6 tr6 stMid args62 tr62 stInner,
        Jvm.runJvmRes umTcrLayer3Hooks 300 ThemeKt_ComposeLifeTheme_1_prog
          (umTcrInitState
            [(0, .i32 (if darkTheme then 1 else 0)),
             (1, .ext (.runListDetailPaneScaffoldSinglePane "Auto-fit" "60")),
             (2, .ext .composer), (3, .i32 0)]
            { localThemeApplied := false }) =
          some (.unit, stTheme) ∧
        stTheme.heap.installedScheme = some (m3DefaultColorScheme darkTheme) ∧
        stTheme.heap.localThemeApplied = true ∧
        stTheme.heap.deferredCalls = [(356, args6, tr6)] ∧
        Jvm.runJvmRes umTcrLayer2Hooks 400 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
          (umTcrInitState (umTcrArgsToSlots 0 args6) { theme := tr6 }) =
          some (.ext .unitObj, stMid) ∧
        stMid.heap.deferredCalls = [(238, args62, tr62)] ∧
        Jvm.runJvmRes umTcrLayer3Hooks 160 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
          (umTcrInitState (umTcrArgsToSlots 0 args62) { theme := tr62 }) =
          some (.ext .unitObj, stInner) ∧
        stInner.heap.theme.allTextsRoleSound = true ∧
        stInner.heap.theme.allTextsWcagAA = true) ∧
    (∀ darkTheme : Bool,
      ∃ endSt,
        Jvm.runJvmRes umTcrLayer3Hooks 300 ThemeKt_ComposeLifeTheme_1_prog
          (umTcrInitState
            [(0, .i32 (if darkTheme then 1 else 0)),
             (1, .ext (.runLabeledSwitch "NoSurface" true true)),
             (2, .ext .composer), (3, .i32 0)]
            { localThemeApplied := false }) =
          some (.unit, endSt) ∧
        endSt.heap.installedScheme = some (m3DefaultColorScheme darkTheme) ∧
        endSt.heap.localThemeApplied = true ∧
        endSt.heap.theme.frames = [] ∧
        endSt.heap.theme.allTextsRoleSound = false ∧
        endSt.heap.theme.allTextsWcagAA = false) ∧
    (∀ darkTheme : Bool,
      ∃ endSt,
        Jvm.runJvmRes umTcrBaseHooks 650 LabeledSwitchKt_LabeledSwitch_prog
          (umTcrInitState
            [(0, .str "Mismatched"), (1, .i32 1), (2, .ext (.lambdaVal "onCheckedChange" [])),
             (3, .ext (.modifier [.background (some .primary) (m3DefaultColorScheme darkTheme).primary])),
             (4, .i32 1), (5, .ext .interactionSource),
             (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
            { theme := SoundThemeTrack.init (m3DefaultColorScheme darkTheme) }) =
          some (.unit, endSt) ∧
        endSt.heap.theme.allTextsRoleSound = false ∧
        endSt.heap.theme.allTextsWcagAA = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro darkTheme
    exact (uiMobile_wave7b_master_theme_contrast_and_roles darkTheme "Auto-fit" "60" 20 (by omega)).1
  · intro darkTheme
    exact umTcr_neg_composeLifeTheme_withoutSurface_fails darkTheme "NoSurface"
  · intro darkTheme
    exact umTcr_neg_modifierBackground_primary_fails darkTheme "Mismatched"

end UiMobile.KotlinJvmVerification

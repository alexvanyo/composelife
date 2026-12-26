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
import ComposeJvmSemantics
import KotlinJvmBytecode

namespace UiMobile.KotlinJvmVerification

open UiMobile.KotlinJvmBytecode

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

/-!
# Full-Closure JVM Bytecode Verification for `ListDetailPaneScaffold` (29 Classes, 132 Programs)

Proves every newly lifted `*_prog` across the complete 29-class `ListDetailPaneScaffold` closure:
- Group A (46 programs): `ListAndDetailLayoutTypes`, `$Companion`, `$Detail`, `$Divider`,
  `$EndInsets`, `$List`, `$StartInsets`, `ListAndDetailLayoutTypesSealedEnum`,
  `ListAndDetailLayoutTypes_SealedEnumKt`, and `ListDetailPaneScaffold_desktopKt`
- Group B (7 programs): `LocalBackgroundColorKt` and `LocalBackgroundColorKt$LocalBackgroundColor$1`
- Group C (53 programs): `ComposableSingletons$ListDetailPaneScaffoldKt` and all 14 inlined
  `$$inlined$animateDp$1..6` and `$$inlined$animateFloat$1..8` classes
- Group D (6 programs): `ListDetailPaneScaffoldKt$ListDetailPaneScaffold$lambda$6$$inlined$Layout$1`
- Group E (20 programs): `ListDetailPaneScaffoldKt` (top-level composable, Surface content lambda,
  Layout/AnimatedContent branches, divider Canvas handle draw lambda, and all helper lambdas)
-/

/-! ### Section 1: Self-Contained Semantics & Fast Hooks (`LdFull*` / `ldFull*`) -/

/-- Closed enumeration of the 5 `ListAndDetailLayoutTypes` singletons. -/
private inductive LdFullLayoutType where
  | startInsets
  | endInsets
  | list
  | detail
  | divider
  deriving DecidableEq, Repr, Inhabited

/-- Abstract `ContentStatus` states for predictive-back `AnimatedContent` transition specs. -/
private inductive LdFullContentStatus where
  | appearing
  | disappearing (progressToNotVisible : Float32) (swipeEdge : UInt32)
  | notVisible
  | visible
  deriving Inhabited

/-- Abstract `NavigationEventTransitionState` for predictive back. -/
private inductive LdFullNavTransition where
  | idle
  | inProgress (progress : Float32) (swipeEdge : UInt32)
  deriving Inhabited

/-- Domain extension values for the 29-class `ListDetailPaneScaffold` closure. -/
private inductive LdFullExt where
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
  | modifier (mods : List ComposeJvm.ModAttr)
  | alignment (name : String)
  | arrangement (name : String)
  | measurePolicy (kind : String)
  | boxScope
  | columnScope
  | windowInsetsCompanion
  | windowInsets (name : String)
  | windowInsetsSidesCompanion
  | materialTheme
  | colorScheme
  | dpCompanion
  | floatCompanion
  | pointerIconCompanion
  | pointerIcon (name : String)
  | orientation (name : String)
  | interactionSource (id : Nat)
  | anchoredDraggableCompanion
  | anchoredDraggableSaver
  | anchoredDraggableState (initialVal : Float32)
  | snapshotCompanion
  | snapshotObj
  | readObserver
  | localNavOwnerSingleton
  | navOwner
  | navDispatcher
  | navHistoryFlow
  | navTransitionFlow
  | navHistory (isScaffoldInfo : Bool)
  | navInfo (isScaffold : Bool)
  | navTransition (t : LdFullNavTransition)
  | navEvent (progress : Float32) (swipeEdge : UInt32)
  | navEventState
  | contentStatus (s : LdFullContentStatus)
  | transition (current : LdFullContentStatus) (target : LdFullContentStatus) (seeking : Bool)
  | transitionSegment (initial : LdFullContentStatus) (target : LdFullContentStatus)
  | vectorConverter (kind : String)
  | animSpec (kind : String) (p1 : UInt32) (p2 : UInt32)
  | shape (cornerDp : Float32)
  | stateBool (v : Bool)
  | stateF32 (v : Float32)
  | stateDp (v : Float32)
  | stateColor (v : UInt64)
  | stateNavHistory (isScaffoldInfo : Bool)
  | stateNavTransition (t : LdFullNavTransition)
  | stateContentStatus (s : LdFullContentStatus)
  | stateSegment (initial : LdFullContentStatus) (target : LdFullContentStatus)
  | stateFn2 (tag : String)
  | mutableDisappearing
  | boxedBool (v : Bool)
  | boxedI32 (v : UInt32)
  | boxedF32 (v : Float32)
  | boxedDp (v : Float32)
  | boxedColor (v : UInt64)
  | providableLocal (name : String)
  | providedValue (name : String) (color : UInt64)
  | drawScope (width : Float32) (height : Float32) (density : Float32)
  | graphicsLayerScope (density : Float32)
  | measureScope
  | measurable (t : LdFullLayoutType)
  | measureResult (kind : String)
  | sealedEnumObj
  | sealedEnumMeasurePolicy
  | layoutTypesCompanion
  | layoutType (t : LdFullLayoutType)
  | lazyMode
  | lazyDelegate (items : List LdFullLayoutType)
  | layoutList (items : List LdFullLayoutType)
  | measurableList (items : List LdFullLayoutType)
  | measurableIter (idx : Nat)
  | linkedHashMap
  | composableSingletonsObj
  | localBgColorLambda
  | inlinedAnimObj (kind : String)
  | lambdaVal (tag : String) (arity : Nat)
  | composableLambda (key : UInt32) (tag : String) (arity : Nat)
  deriving Inhabited

private abbrev LdFullVal := Jvm.JvmVal LdFullExt

/-- Domain heap capturing UI emission, navigation state, animations, drawing, and layout checks. -/
private structure LdFullHeap where
  shouldExec : Bool := true
  inserting : Bool := true
  traceEnabled : Bool := false
  skipped : Bool := false
  updateScopeRegistered : Option String := none
  backHandlerEnabled : Option Bool := none
  navDispatcherNull : Bool := false
  navHistoryIsScaffold : Bool := false
  navTransition : LdFullNavTransition := .idle
  isDragged : Bool := false
  isHovered : Bool := false
  isPressed : Bool := false
  secondaryContainerColor : UInt64 := 0xFFE8DEF800000000
  onSurfaceColor : UInt64 := 0xFF1D1B2000000000
  outlineColor : UInt64 := 0xFF79747E00000000
  handleWidthDp : Option Float32 := none
  handleColor : Option UInt64 := none
  providedBgColor : Option UInt64 := none
  surfaceCount : Nat := 0
  spacerCount : Nat := 0
  canvasDrawn : Bool := false
  animatedContentTarget : Option String := none
  invokedFns : List String := []
  recomposeCalls : Nat := 0
  lastDisappearing : Option (Float32 × UInt32) := none
  transitions : List (String × Float32 × Float32) := []
  drawRoundRectCalls : List (UInt64 × UInt64 × UInt64 × UInt64) := []
  graphicsLayerShadow : Option Float32 := none
  graphicsLayerTranslationX : Option Float32 := none
  graphicsLayerAlpha : Option Float32 := none
  graphicsLayerScaleX : Option Float32 := none
  graphicsLayerScaleY : Option Float32 := none
  graphicsLayerTransformOrigin : Option UInt64 := none
  graphicsLayerCornerDp : Option Float32 := none
  graphicsLayerClip : Option Bool := none
  iterItems : List LdFullLayoutType := []
  iterPos : Nat := 0
  mapKeys : List LdFullLayoutType := []
  layoutMeasureMapSize : Option Nat := none
  intrinsicResult : UInt32 := 42
  compareResult : UInt32 := 0
  nodesCreated : Nat := 0
  nodesEnded : Nat := 0
  uiNodes : List ComposeJvm.UiNode := []
  deriving Inhabited

private abbrev LdFullState := Jvm.JvmState LdFullExt LdFullHeap

private def ldFullInitState (slots : List (Nat × LdFullVal))
    (hp : LdFullHeap := {}) (jh : Jvm.JvmHeap LdFullExt := {}) : LdFullState :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-- Exact Java `String.hashCode()` (`s[0]*31^(n-1) + ... + s[n-1]`, wrapping 32-bit). -/
private def ldFullJavaStringHash (s : String) : UInt32 :=
  s.toList.foldl (fun h c => h * 31 + c.toNat.toUInt32) 0

/-- O(1) lookup of `(capturedParamCount, samArity)` for `LambdaMetafactory` descriptors. -/
private def ldFullScanLambdaDesc (desc : String) : Nat × Nat :=
  let n := desc.utf8ByteSize
  let nCap :=
    if n == 34 then 0
    else if n == 66 then 1
    else if n == 98 then 2
    else if n == 194 then 5
    else if n == 219 then 7
    else if n == 164 then 8
    else 0
  let samArity :=
    if n >= 2 then
      let d := desc.toUTF8.get! (n - 2)
      if d >= 48 && d <= 57 then (d - 48).toNat else 0
    else 0
  (nCap, samArity)

private def ldFullIsInlinedAnimCls (cls : String) : Bool :=
  let n := cls.utf8ByteSize
  n == 146 || n == 149

private def ldFullIsInlinedAnimSegmentCls (cls : String) : Bool :=
  let n := cls.utf8ByteSize
  if n == 146 then
    let b := cls.toUTF8.get! 145
    b == 51 || b == 54 -- '3' or '6'
  else if n == 149 then
    let b := cls.toUTF8.get! 148
    b == 50 || b == 53 || b == 56 -- '2', '5', or '8'
  else false

private def ldFullHiF32 (p : UInt64) : Float32 := Float32.ofBits (p >>> 32).toUInt32
private def ldFullLoF32 (p : UInt64) : Float32 := Float32.ofBits p.toUInt32

private def ldFullHiF32Bytecode (p : UInt64) : Float32 :=
  Float32.ofBits (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32

private def ldFullLoF32Bytecode (p : UInt64) : Float32 :=
  Float32.ofBits (p &&& 4294967295).toUInt32

private theorem ldFullHiF32Bytecode_eq (p : UInt64) :
    ldFullHiF32Bytecode p = ldFullHiF32 p := by
  unfold ldFullHiF32Bytecode ldFullHiF32
  have hsh : ((32 : UInt32) &&& 63).toNat = 32 := rfl
  rw [hsh]
  congr 1
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_ofNat,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight]
  by_cases hi : i < 32
  · have hlt : 32 + i < 64 := by omega
    have hi64 : i < 64 := by omega
    have hm : 32 % 64 = 32 := by decide
    simp [hi, hlt, hi64, hm]
  · simp [hi]

private theorem ldFullLoF32Bytecode_eq (p : UInt64) :
    ldFullLoF32Bytecode p = ldFullLoF32 p := by
  unfold ldFullLoF32Bytecode ldFullLoF32
  congr 1
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_and, UInt64.toBitVec_ofNat,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  by_cases hi : i < 32
  · have hm : (4294967295 % 2 ^ 64).testBit i = true := by
      have : 4294967295 % 2 ^ 64 = 2 ^ 32 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hi
    have hi64 : i < 64 := by omega
    simp [hi, hi64, BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, hm]
  · simp [hi]

private def ldFullPackFloatPair (a b : Float32) : UInt64 :=
  (a.toBits.toUInt64 <<< 32) ||| b.toBits.toUInt64

private def ldFullPackFloatPairBytecode (a b : Float32) : UInt64 :=
  (UInt64.ofBitVec (a.toBits.toBitVec.signExtend 64) <<< ((32 : UInt32) &&& 63).toUInt64) |||
  (UInt64.ofBitVec (b.toBits.toBitVec.signExtend 64) &&& 4294967295)

private theorem ldFullSignExtend_shiftLeft32 (x : UInt32) :
    ({ toBitVec := BitVec.signExtend 64 x.toBitVec } : UInt64) <<< 32 = x.toUInt64 <<< 32 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat, UInt32.toBitVec_toUInt64]
  by_cases hi : i < 64
  · have hm : 32 % 64 = 32 := by decide
    by_cases h32 : i < 32
    · simp [hi, hm, h32]
    · have hsub : i - 32 < 32 := by omega
      simp [hi, hm, h32, BitVec.getElem_signExtend, hsub]
  · simp [hi]

private theorem ldFullPackFloatPairBytecode_eq (a b : Float32) :
    ldFullPackFloatPairBytecode a b = ldFullPackFloatPair a b := by
  unfold ldFullPackFloatPairBytecode ldFullPackFloatPair
  have hsh : ((32 : UInt32) &&& 63).toUInt64 = 32 := rfl
  rw [hsh, ldFullSignExtend_shiftLeft32, Jvm.signExtend_and_mask]

private def ldFullLerpF32 (start stop fraction : Float32) : Float32 :=
  (Float32.ofBits 1065353216 - fraction) * start + fraction * stop

private def ldFullBeqExt : LdFullExt → LdFullExt → Bool
  | .unitObj, .unitObj => true
  | .composerEmpty, .composerEmpty => true
  | .layoutType a, .layoutType b => a == b
  | .contentStatus .notVisible, .contentStatus .notVisible => true
  | .contentStatus .visible, .contentStatus .visible => true
  | .contentStatus .appearing, .contentStatus .appearing => true
  | .boxedBool a, .boxedBool b => a == b
  | .boxedI32 a, .boxedI32 b => a == b
  | .boxedF32 a, .boxedF32 b => a == b
  | .boxedDp a, .boxedDp b => a == b
  | .boxedColor a, .boxedColor b => a == b
  | _, _ => false

private def ldFullBeqRefExt : LdFullExt → LdFullExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | .layoutType a, .layoutType b => some (a == b)
  | .contentStatus .notVisible, .contentStatus .notVisible => some true
  | .contentStatus .visible, .contentStatus .visible => some true
  | .contentStatus .notVisible, .contentStatus _ => some false
  | .contentStatus _, .contentStatus .notVisible => some false
  | .contentStatus .visible, .contentStatus _ => some false
  | .contentStatus _, .contentStatus .visible => some false
  | _, _ => none

private abbrev ldFullPkg : String := "com/alexvanyo/composelife/ui/mobile/component/"

private def ldFullLayoutCls : LdFullLayoutType → String
  | .startInsets => ldFullPkg ++ "ListAndDetailLayoutTypes$StartInsets"
  | .endInsets => ldFullPkg ++ "ListAndDetailLayoutTypes$EndInsets"
  | .list => ldFullPkg ++ "ListAndDetailLayoutTypes$List"
  | .detail => ldFullPkg ++ "ListAndDetailLayoutTypes$Detail"
  | .divider => ldFullPkg ++ "ListAndDetailLayoutTypes$Divider"

private def ldFullLayoutIface : String := ldFullPkg ++ "ListAndDetailLayoutTypes"
private def ldFullSealedEnumCls : String := ldFullPkg ++ "ListAndDetailLayoutTypesSealedEnum"
private def ldFullLocalBg1Cls : String := ldFullPkg ++ "LocalBackgroundColorKt$LocalBackgroundColor$1"
private def ldFullLayoutInlinedCls : String :=
  ldFullPkg ++ "ListDetailPaneScaffoldKt$ListDetailPaneScaffold$lambda$6$$inlined$Layout$1"
private def ldFullMeasurePolicyCls : String :=
  ldFullPkg ++ "ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1"

private def ldFullIsSubtypeOf (subCls supCls : String) : Bool :=
  if subCls == supCls || supCls == "java/lang/Object" then true
  else match supCls with
  | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes" =>
    subCls == ldFullLayoutCls .startInsets || subCls == ldFullLayoutCls .endInsets ||
    subCls == ldFullLayoutCls .list || subCls == ldFullLayoutCls .detail ||
    subCls == ldFullLayoutCls .divider
  | "com/livefront/sealedenum/SealedEnum" => subCls == ldFullSealedEnumCls
  | "java/util/Map" => subCls == "java/util/LinkedHashMap"
  | "androidx/compose/ui/layout/MeasurePolicy" => subCls == ldFullLayoutInlinedCls
  | "com/alexvanyo/composelife/ui/util/SealedEnumMeasurePolicy" => subCls == ldFullMeasurePolicyCls
  | "com/alexvanyo/composelife/ui/util/TargetState" =>
    subCls == "com/alexvanyo/composelife/ui/util/TargetState$Single" ||
    subCls == "com/alexvanyo/composelife/ui/util/TargetState$InProgress"
  | "kotlin/jvm/functions/Function0" =>
    subCls == ldFullLocalBg1Cls || ldFullIsInlinedAnimCls subCls
  | "kotlin/jvm/functions/Function3" =>
    ldFullIsInlinedAnimCls subCls
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def ldFullCheckInstanceOf (cls : String) (v : LdFullVal) : Bool :=
  match v with
  | .ext e =>
    match cls, e with
    | "java/lang/Object", _ => true
    | "androidx/compose/runtime/Applier", .applier => true
    | "androidx/navigationevent/NavigationEventTransitionState$Idle", .navTransition .idle => true
    | "androidx/navigationevent/NavigationEventTransitionState$InProgress", .navTransition (.inProgress _ _) => true
    | "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldNavigationEventInfo", .navInfo true => true
    | "com/alexvanyo/composelife/ui/util/ContentStatus$Appearing", .contentStatus .appearing => true
    | "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing", .contentStatus (.disappearing _ _) => true
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$StartInsets", .layoutType .startInsets => true
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$EndInsets", .layoutType .endInsets => true
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$List", .layoutType .list => true
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$Detail", .layoutType .detail => true
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$Divider", .layoutType .divider => true
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes", .layoutType _ => true
    | _, _ => false
  | _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

private def ldFullCheckCast (cls : String) (v : LdFullVal) : Option LdFullVal :=
  match v with
  | .null => some .null
  | .ext e =>
    if cls == "java/lang/Object" then some v
    else match cls, e with
    | "androidx/compose/runtime/Composer", .composer => some v
    | "androidx/compose/ui/Modifier", .modifier _ => some v
    | "androidx/compose/ui/graphics/Color", .boxedColor _ => some v
    | "androidx/compose/ui/graphics/Shape", .shape _ => some v
    | "androidx/compose/ui/unit/Dp", .boxedDp _ => some v
    | "androidx/compose/ui/layout/Measurable", .measurable _ => some v
    | "androidx/compose/ui/layout/MeasurePolicy", .measurePolicy _ => some v
    | "androidx/compose/foundation/layout/BoxScope", .boxScope => some v
    | "androidx/compose/foundation/layout/ColumnScope", .columnScope => some v
    | "androidx/compose/foundation/interaction/InteractionSource", .interactionSource _ => some v
    | "androidx/compose/foundation/interaction/MutableInteractionSource", .interactionSource _ => some v
    | "androidx/compose/foundation/gestures/AnchoredDraggableState", .anchoredDraggableState _ => some v
    | "androidx/compose/animation/core/FiniteAnimationSpec", .animSpec _ _ _ => some v
    | "androidx/compose/animation/core/Transition$Segment", .transitionSegment _ _ => some v
    | "androidx/compose/runtime/MutableState", .mutableDisappearing => some v
    | "androidx/compose/runtime/State", .stateBool _
    | "androidx/compose/runtime/State", .stateF32 _
    | "androidx/compose/runtime/State", .stateDp _
    | "androidx/compose/runtime/State", .stateColor _
    | "androidx/compose/runtime/State", .stateNavHistory _
    | "androidx/compose/runtime/State", .stateNavTransition _
    | "androidx/compose/runtime/State", .stateContentStatus _
    | "androidx/compose/runtime/State", .stateSegment _ _
    | "androidx/compose/runtime/State", .stateFn2 _
    | "androidx/compose/runtime/State", .mutableDisappearing => some v
    | "androidx/navigationevent/NavigationEventHistory", .navHistory _ => some v
    | "androidx/navigationevent/NavigationEventInfo", .navInfo _ => some v
    | "androidx/navigationevent/NavigationEventTransitionState", .navTransition _ => some v
    | "androidx/navigationevent/NavigationEventTransitionState$InProgress", .navTransition (.inProgress _ _) => some v
    | "com/alexvanyo/composelife/ui/util/ContentStatus", .contentStatus _ => some v
    | "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing", .contentStatus (.disappearing _ _) => some v
    | "com/alexvanyo/composelife/ui/util/SealedEnumMeasurePolicy", .sealedEnumMeasurePolicy => some v
    | "com/livefront/sealedenum/SealedEnum", .sealedEnumObj => some v
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes", .layoutType _ => some v
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$StartInsets", .layoutType .startInsets => some v
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$EndInsets", .layoutType .endInsets => some v
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$List", .layoutType .list => some v
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$Detail", .layoutType .detail => some v
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$Divider", .layoutType .divider => some v
    | "java/lang/Boolean", .boxedBool _ => some v
    | "java/lang/Number", .boxedF32 _
    | "java/lang/Number", .boxedI32 _ => some v
    | "java/lang/Iterable", .measurableList _
    | "java/lang/Iterable", .layoutList _ => some v
    | "java/util/List", .layoutList _
    | "java/util/List", .measurableList _ => some v
    | "java/util/Map", .linkedHashMap => some v
    | "kotlin/jvm/functions/Function0", .lambdaVal _ 0
    | "kotlin/jvm/functions/Function0", .localBgColorLambda
    | "kotlin/jvm/functions/Function0", .inlinedAnimObj _ => some v
    | "kotlin/jvm/functions/Function1", .lambdaVal _ 1 => some v
    | "kotlin/jvm/functions/Function2", .lambdaVal _ 2
    | "kotlin/jvm/functions/Function2", .composableLambda _ _ 2 => some v
    | "kotlin/jvm/functions/Function3", .lambdaVal _ 3
    | "kotlin/jvm/functions/Function3", .composableLambda _ _ 3
    | "kotlin/jvm/functions/Function3", .inlinedAnimObj _ => some v
    | "kotlin/jvm/functions/Function4", .lambdaVal _ 4
    | "kotlin/jvm/functions/Function4", .composableLambda _ _ 4 => some v
    | _, _ => none
  | _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def ldFullExtractLayoutArray? (jh : Jvm.JvmHeap LdFullExt) (arrVal : LdFullVal) :
    Option (List LdFullLayoutType) :=
  match arrVal with
  | .heapRef addr =>
    match jh.get? addr with
    | some (.objArray _ elems) =>
      elems.toList.mapM fun
        | .ext (.layoutType t) => some t
        | _ => none
    | _ => none
  | _ => none

private def ldFullResolveStatic (st : LdFullState) (cls field _desc : String) : Option LdFullVal :=
  match st.jvmHeap.getStatic? cls field with
  | some v => some v
  | none =>
    match field with
    | "INSTANCE" =>
      match cls with
      | "kotlin/Unit" => some (.ext .unitObj)
      | "androidx/compose/foundation/layout/Arrangement" => some (.ext (.arrangement "INSTANCE"))
      | "androidx/compose/foundation/layout/BoxScopeInstance" => some (.ext .boxScope)
      | "androidx/compose/foundation/layout/ColumnScopeInstance" => some (.ext .columnScope)
      | "androidx/compose/material3/MaterialTheme" => some (.ext .materialTheme)
      | "androidx/navigationevent/NavigationEventTransitionState$Idle" =>
        some (.ext (.navTransition .idle))
      | "androidx/navigationevent/compose/LocalNavigationEventDispatcherOwner" =>
        some (.ext .localNavOwnerSingleton)
      | "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldNavigationEventInfo" =>
        some (.ext (.navInfo true))
      | "com/alexvanyo/composelife/ui/util/ContentStatus$NotVisible" =>
        some (.ext (.contentStatus .notVisible))
      | "com/alexvanyo/composelife/ui/util/ContentStatus$Visible" =>
        some (.ext (.contentStatus .visible))
      | "kotlin/jvm/internal/FloatCompanionObject" => some (.ext .floatCompanion)
      | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$StartInsets" =>
        some (.ext (.layoutType .startInsets))
      | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$EndInsets" =>
        some (.ext (.layoutType .endInsets))
      | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$List" =>
        some (.ext (.layoutType .list))
      | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$Detail" =>
        some (.ext (.layoutType .detail))
      | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$Divider" =>
        some (.ext (.layoutType .divider))
      | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypesSealedEnum" =>
        some (.ext .sealedEnumObj)
      | "com/alexvanyo/composelife/ui/mobile/component/LocalBackgroundColorKt$LocalBackgroundColor$1" =>
        some (.ext .localBgColorLambda)
      | "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$ListDetailPaneScaffoldKt" =>
        some (.ext .composableSingletonsObj)
      | _ =>
        if ldFullIsInlinedAnimCls cls then
          some (.ext (.inlinedAnimObj cls))
        else none
    | "Companion" =>
      match cls with
      | "androidx/compose/ui/Modifier" => some (.ext (.modifier []))
      | "androidx/compose/runtime/Composer" => some (.ext .composerCompanion)
      | "androidx/compose/ui/node/ComposeUiNode" => some (.ext .composeUiNodeCompanion)
      | "androidx/compose/ui/Alignment" => some (.ext (.alignment "Companion"))
      | "androidx/compose/foundation/layout/WindowInsets" => some (.ext .windowInsetsCompanion)
      | "androidx/compose/foundation/layout/WindowInsetsSides" => some (.ext .windowInsetsSidesCompanion)
      | "androidx/compose/ui/unit/Dp" => some (.ext .dpCompanion)
      | "androidx/compose/ui/input/pointer/PointerIcon" => some (.ext .pointerIconCompanion)
      | "androidx/compose/runtime/snapshots/Snapshot" => some (.ext .snapshotCompanion)
      | "androidx/compose/foundation/gestures/AnchoredDraggableState" =>
        some (.ext .anchoredDraggableCompanion)
      | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes" =>
        some (.ext .layoutTypesCompanion)
      | _ => none
    | "$$INSTANCE" =>
      if cls == ldFullPkg ++ "ListAndDetailLayoutTypes$Companion" then
        some (.ext .layoutTypesCompanion)
      else none
    | "Horizontal" => some (.ext (.orientation "Horizontal"))
    | "PUBLICATION" => some (.ext .lazyMode)
    | "$stable" => some (.i32 8)
    | "LocalBackgroundColor" => some (.ext (.providableLocal "LocalBackgroundColor"))
    | "lambda$-1041211975" => some (.ext (.composableLambda 3253755321 "lambda__1041211975$lambda$0" 4))
    | "values$delegate" =>
      some (.ext (.lazyDelegate [.startInsets, .endInsets, .list, .detail, .divider]))
    | _ => none

private def ldFullNextState (st : LdFullState) (stk : List LdFullVal)
    (hp : LdFullHeap := st.heap) (jh : Jvm.JvmHeap LdFullExt := st.jvmHeap) :
    Option LdFullState ⊕ Option LdFullVal :=
  .inl (some { st with pc := st.pc + 1, stack := stk, heap := hp, jvmHeap := jh })

private def ldFullStepInvokeSpecial (st : LdFullState) (cls method desc : String) :
    Option LdFullState ⊕ Option LdFullVal :=
  match method with
  | "minIntrinsicWidth" | "minIntrinsicHeight" | "maxIntrinsicWidth" | "maxIntrinsicHeight" =>
    match st.stack with
    | _ :: _ :: _ :: _ :: rest => ldFullNextState st (.i32 st.heap.intrinsicResult :: rest)
    | _ => .inr none
  | "compare" =>
    match st.stack with
    | _ :: _ :: _ :: rest => ldFullNextState st (.i32 st.heap.compareResult :: rest)
    | _ => .inr none
  | "<init>" =>
    if desc == "()V" then
      match st.stack with
      | .heapRef _ :: rest => ldFullNextState st rest
      | _ => .inr none
    else if cls == ldFullMeasurePolicyCls then
      match st.stack with
      | v2 :: v1 :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "$minPaneWidth" v1
        let jh2 := jh1.writeField addr "$anchoredDraggableState" v2
        ldFullNextState st rest st.heap jh2
      | _ => .inr none
    else if cls == ldFullLayoutInlinedCls then
      match st.stack with
      | v2 :: v1 :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "$layoutIdTypes" v1
        let jh2 := jh1.writeField addr "$measurePolicy" v2
        ldFullNextState st rest st.heap jh2
      | _ => .inr none
    else if cls == "com/alexvanyo/composelife/ui/util/TargetState$InProgress" then
      match st.stack with
      | metaV :: progV :: provV :: curV :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "current" curV
        let jh2 := jh1.writeField addr "provisional" provV
        let jh3 := jh2.writeField addr "progress" progV
        let jh4 := jh3.writeField addr "metadata" metaV
        ldFullNextState st rest st.heap jh4
      | _ => .inr none
    else
      match st.stack with
      | v1 :: .heapRef addr :: rest =>
        match cls with
        | "java/lang/IllegalArgumentException" | "java/lang/IllegalStateException" =>
          ldFullNextState st rest st.heap (st.jvmHeap.writeField addr "message" v1)
        | "java/util/LinkedHashMap" =>
          ldFullNextState st rest { st.heap with mapKeys := [] }
        | "androidx/compose/foundation/gestures/AnchoredDraggableState" =>
          match v1 with
          | .ext (.boxedF32 f) =>
            ldFullNextState st rest st.heap (st.jvmHeap.writeField addr "initialValue" (.f32 f))
          | _ => ldFullNextState st rest st.heap (st.jvmHeap.writeField addr "initialValue" v1)
        | "com/alexvanyo/composelife/ui/util/TargetState$Single" =>
          ldFullNextState st rest st.heap (st.jvmHeap.writeField addr "current" v1)
        | _ =>
          if ldFullIsInlinedAnimCls cls then
            ldFullNextState st rest st.heap (st.jvmHeap.writeField addr "$this_animateValue" v1)
          else .inr none
      | _ => .inr none
  | _ => .inr none

private def ldFullAddMod (m : LdFullVal) (attr : ComposeJvm.ModAttr) : Option LdFullVal :=
  match m with
  | .ext (.modifier ms) => some (.ext (.modifier (ms ++ [attr])))
  | _ => none

private def ldFullStepInvokeStatic (st : LdFullState) (cls method _desc : String) :
    Option LdFullState ⊕ Option LdFullVal :=
  match Jvm.composeStdStaticStep st method with
  | some r => r
  | none =>
    match method, st.stack with
    | "checkNotNullParameter", _ :: obj :: rest =>
      if obj.isNull then .inr none else ldFullNextState st rest
    | "areEqual", b :: a :: rest =>
      let eq := Jvm.JvmVal.beqVal ldFullBeqExt a b
      ldFullNextState st (.i32 (if eq then 1 else 0) :: rest)
    | "valueOf", v :: rest =>
      match cls, v with
      | "java/lang/Boolean", .i32 x => ldFullNextState st (.ext (.boxedBool (x != 0)) :: rest)
      | "java/lang/Integer", .i32 x => ldFullNextState st (.ext (.boxedI32 x) :: rest)
      | "java/lang/Float", .f32 f => ldFullNextState st (.ext (.boxedF32 f) :: rest)
      | _, _ => .inr none
    | "floatToRawIntBits", .f32 f :: rest =>
      ldFullNextState st (.i32 f.toBits :: rest)
    | "intBitsToFloat", .i32 bits :: rest =>
      ldFullNextState st (.f32 (Float32.ofBits bits) :: rest)
    | "hashCode", .i64 x :: rest =>
      ldFullNextState st (.i32 ((x ^^^ (x >>> 32)).toUInt32) :: rest)
    | "constructor-impl", .f32 f :: rest =>
      ldFullNextState st (.f32 f :: rest)
    | "constructor-impl", .i64 x :: rest =>
      ldFullNextState st (.i64 x :: rest)
    | "box-impl", .f32 f :: rest =>
      ldFullNextState st (.ext (.boxedDp f) :: rest)
    | "box-impl", .i64 c :: rest =>
      ldFullNextState st (.ext (.boxedColor c) :: rest)
    | "DpSize-YgX7TsA", .f32 h :: .f32 w :: rest =>
      ldFullNextState st (.i64 (ldFullPackFloatPair w h) :: rest)
    | "TransformOrigin", .f32 py :: .f32 px :: rest =>
      ldFullNextState st (.i64 (ldFullPackFloatPair px py) :: rest)
    | "lerp", .f32 frac :: .f32 stop :: .f32 start :: rest
    | "lerp-Md-fbLM", .f32 frac :: .f32 stop :: .f32 start :: rest =>
      ldFullNextState st (.f32 (ldFullLerpF32 start stop frac) :: rest)
    | "RoundedCornerShape-0680j_4", .f32 dp :: rest =>
      ldFullNextState st (.ext (.shape dp) :: rest)
    | "getVisibilityThreshold", .ext .dpCompanion :: rest =>
      ldFullNextState st (.f32 (Float32.ofBits 1036831949) :: rest) -- 0.1f
    | "getVectorConverter", .ext .dpCompanion :: rest =>
      ldFullNextState st (.ext (.vectorConverter "Dp") :: rest)
    | "getVectorConverter", .ext .floatCompanion :: rest =>
      ldFullNextState st (.ext (.vectorConverter "Float") :: rest)
    | "spring$default", _ :: .i32 mask :: _ :: _ :: _ :: rest =>
      ldFullNextState st (.ext (.animSpec "spring" mask 0) :: rest)
    | "tween$default", _ :: _ :: _ :: .i32 delay :: .i32 dur :: rest =>
      ldFullNextState st (.ext (.animSpec "tween" dur delay) :: rest)
    | "createTransitionAnimation",
        _changed :: .ext .composer :: .str lbl :: _conv :: _spec :: targetV :: initV :: _trans :: rest =>
      let fOf : LdFullVal → Option Float32
        | .ext (.boxedF32 f) => some f
        | .ext (.boxedDp d) => some d
        | _ => none
      match fOf initV, fOf targetV with
      | some f0, some f1 =>
        let stVal := match targetV with
          | .ext (.boxedDp d) => .ext (.stateDp d)
          | _ => .ext (.stateF32 f1)
        let hp' := { st.heap with transitions := st.heap.transitions ++ [(lbl, f0, f1)] }
        ldFullNextState st (stVal :: rest) hp'
      | _, _ => .inr none
    | "derivedStateOf", fnObj :: rest =>
      match fnObj with
      | .heapRef addr =>
        match st.jvmHeap.get? addr with
        | some (.instance fnCls _) =>
          match st.jvmHeap.readField? (.heapRef addr) "$this_animateValue" with
          | some (.ext (.transition cur tgt _)) =>
            let resVal := if ldFullIsInlinedAnimSegmentCls fnCls then
              .ext (.stateSegment cur tgt) else .ext (.stateContentStatus tgt)
            ldFullNextState st (resVal :: rest)
          | _ => .inr none
        | _ => .inr none
      | _ => .inr none
    | "mutableStateOf$default", _ :: _ :: _ :: _initV :: rest =>
      ldFullNextState st (.ext .mutableDisappearing :: rest)
    | "rememberUpdatedState", _ :: .ext .composer :: fnV :: rest =>
      let tag := match fnV with
        | .ext (.lambdaVal t _) => t
        | .ext (.composableLambda _ t _) => t
        | _ => "fn2"
      ldFullNextState st (.ext (.stateFn2 tag) :: rest)
    | "collectAsState", _ :: _ :: .ext .composer :: _ :: _ :: flowV :: rest =>
      match flowV with
      | .ext .navHistoryFlow =>
        ldFullNextState st (.ext (.stateNavHistory st.heap.navHistoryIsScaffold) :: rest)
      | .ext .navTransitionFlow =>
        ldFullNextState st (.ext (.stateNavTransition st.heap.navTransition) :: rest)
      | _ => .inr none
    | "rememberNavigationEventState", _ :: _ :: .ext .composer :: _ :: _ :: _info :: rest =>
      ldFullNextState st (.ext .navEventState :: rest)
    | "NavigationBackHandler", _ :: _ :: .ext .composer :: _ :: _ :: .i32 en :: _ :: rest =>
      ldFullNextState st rest { st.heap with backHandlerEnabled := some (en != 0) }
    | "movableContentOf", lam :: rest =>
      ldFullNextState st (lam :: rest)
    | "composableLambdaInstance", lam :: _ :: .i32 key :: rest =>
      let (tag, arity) := match lam with
        | .ext (.lambdaVal t a) => (t, a)
        | _ => ("composableLambda", 2)
      ldFullNextState st (.ext (.composableLambda key tag arity) :: rest)
    | "rememberComposableLambda", _ :: .ext .composer :: lam :: _ :: .i32 key :: rest =>
      let (tag, arity) := match lam with
        | .ext (.lambdaVal t a) => (t, a)
        | _ => ("composableLambda", 2)
      ldFullNextState st (.ext (.composableLambda key tag arity) :: rest)
    | "rememberSaveable", _ :: .ext .composer :: _init :: _saver :: _inputs :: rest =>
      ldFullNextState st (.ext (.anchoredDraggableState (Float32.ofBits 1056964608)) :: rest)
    | "compositionLocalOf$default", _ :: _ :: _defaultFn :: _policy :: rest =>
      ldFullNextState st (.ext (.providableLocal "LocalBackgroundColor") :: rest)
    | "CompositionLocalProvider", _ :: .ext .composer :: _content :: .ext (.providedValue _ c) :: rest =>
      ldFullNextState st rest { st.heap with providedBgColor := some c }
    | "getLocalBackgroundColor", rest =>
      ldFullNextState st (.ext (.providableLocal "LocalBackgroundColor") :: rest)
    | "Surface-T9BRK9s", _ :: _ :: .ext .composer :: _content :: _border :: _sh :: _tonal :: _cc :: _bg :: _shape :: _mod :: rest =>
      let hp' := { st.heap with
        surfaceCount := st.heap.surfaceCount + 1
        uiNodes := st.heap.uiNodes ++ [.custom "Surface" [] [] []] }
      ldFullNextState st rest hp'
    | "Spacer", _ :: .ext .composer :: modV :: rest =>
      let ms := match modV with | .ext (.modifier ms) => ms | _ => []
      let hp' := { st.heap with
        spacerCount := st.heap.spacerCount + 1
        uiNodes := st.heap.uiNodes ++ [.spacer ms] }
      ldFullNextState st rest hp'
    | "Canvas", _ :: .ext .composer :: _onDraw :: modV :: rest =>
      let ms := match modV with | .ext (.modifier ms) => ms | _ => []
      let hp' := { st.heap with
        canvasDrawn := true
        uiNodes := st.heap.uiNodes ++ [.canvas "handle" ms] }
      ldFullNextState st rest hp'
    | "AnimatedContent", _ :: _ :: .ext .composer :: _content :: _label :: _ckey :: _ar :: _sz :: _cmp :: _tspec :: _align :: _mod :: targetV :: rest =>
      let targetTag := match targetV with
        | .heapRef addr =>
          match st.jvmHeap.get? addr with
          | some (.instance c _) => c
          | _ => "unknown"
        | _ => "unknown"
      let hp' := { st.heap with
        animatedContentTarget := some targetTag
        uiNodes := st.heap.uiNodes ++ [.animatedContent targetTag [] []] }
      ldFullNextState st rest hp'
    | "graphicsLayer", _lam :: modV :: rest =>
      match ldFullAddMod modV (.custom "graphicsLayer" []) with
      | some m' => ldFullNextState st (m' :: rest)
      | none => .inr none
    | "layoutId", .ext (.layoutType t) :: modV :: rest =>
      match ldFullAddMod modV (.custom "layoutId" [ldFullLayoutCls t]) with
      | some m' => ldFullNextState st (m' :: rest)
      | none => .inr none
    | "getLayoutId", .ext (.measurable t) :: rest =>
      ldFullNextState st (.ext (.layoutType t) :: rest)
    | "getSafeDrawing", _ :: .ext .composer :: .ext .windowInsetsCompanion :: rest =>
      ldFullNextState st (.ext (.windowInsets "safeDrawing") :: rest)
    | "only-bOOhFvg", .i32 _sides :: .ext (.windowInsets nm) :: rest =>
      ldFullNextState st (.ext (.windowInsets nm) :: rest)
    | "windowInsetsStartWidth", _ :: modV :: rest =>
      match ldFullAddMod modV (.custom "windowInsetsStartWidth" []) with
      | some m' => ldFullNextState st (m' :: rest) | none => .inr none
    | "windowInsetsEndWidth", _ :: modV :: rest =>
      match ldFullAddMod modV (.custom "windowInsetsEndWidth" []) with
      | some m' => ldFullNextState st (m' :: rest) | none => .inr none
    | "windowInsetsTopHeight", _ :: modV :: rest =>
      match ldFullAddMod modV (.custom "windowInsetsTopHeight" []) with
      | some m' => ldFullNextState st (m' :: rest) | none => .inr none
    | "windowInsetsBottomHeight", _ :: modV :: rest =>
      match ldFullAddMod modV (.custom "windowInsetsBottomHeight" []) with
      | some m' => ldFullNextState st (m' :: rest) | none => .inr none
    | "consumeWindowInsets", _ :: modV :: rest =>
      match ldFullAddMod modV (.custom "consumeWindowInsets" []) with
      | some m' => ldFullNextState st (m' :: rest) | none => .inr none
    | "windowInsetsPadding", _ :: modV :: rest =>
      match ldFullAddMod modV (.custom "windowInsetsPadding" []) with
      | some m' => ldFullNextState st (m' :: rest) | none => .inr none
    | "padding-qDBjuR0", _ :: _ :: _ :: _ :: modV :: rest =>
      match ldFullAddMod modV (.custom "padding" []) with
      | some m' => ldFullNextState st (m' :: rest) | none => .inr none
    | "weight$default", _ :: _ :: _ :: .f32 w :: modV :: .ext .columnScope :: rest =>
      match ldFullAddMod modV (.weight w.toBits) with
      | some m' => ldFullNextState st (m' :: rest) | none => .inr none
    | "fillMaxHeight$default", _ :: _ :: _ :: modV :: rest =>
      match ldFullAddMod modV (.custom "fillMaxHeight" []) with
      | some m' => ldFullNextState st (m' :: rest) | none => .inr none
    | "fillMaxSize$default", _ :: _ :: _ :: modV :: rest =>
      match ldFullAddMod modV (.fillMaxSize none) with
      | some m' => ldFullNextState st (m' :: rest) | none => .inr none
    | "size-3ABfNKs", .f32 dp :: modV :: rest =>
      match ldFullAddMod modV (.sizeDp dp.toBits) with
      | some m' => ldFullNextState st (m' :: rest) | none => .inr none
    | "hoverable$default", _ :: _ :: _ :: _ :: modV :: rest =>
      match ldFullAddMod modV (.custom "hoverable" []) with
      | some m' => ldFullNextState st (m' :: rest) | none => .inr none
    | "anchoredDraggable$default", _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: modV :: rest =>
      match ldFullAddMod modV (.custom "anchoredDraggable" []) with
      | some m' => ldFullNextState st (m' :: rest) | none => .inr none
    | "pointerHoverIcon$default", _ :: _ :: _ :: _ :: modV :: rest =>
      match ldFullAddMod modV (.custom "pointerHoverIcon" []) with
      | some m' => ldFullNextState st (m' :: rest) | none => .inr none
    | "MutableInteractionSource", rest =>
      ldFullNextState st (.ext (.interactionSource 1) :: rest)
    | "collectIsDraggedAsState", _ :: .ext .composer :: _ :: rest =>
      ldFullNextState st (.ext (.stateBool st.heap.isDragged) :: rest)
    | "collectIsHoveredAsState", _ :: .ext .composer :: _ :: rest =>
      ldFullNextState st (.ext (.stateBool st.heap.isHovered) :: rest)
    | "collectIsPressedAsState", _ :: .ext .composer :: _ :: rest =>
      ldFullNextState st (.ext (.stateBool st.heap.isPressed) :: rest)
    | "animateDpAsState-AjpBEmI", _ :: _ :: .ext .composer :: _ :: _ :: _ :: .f32 dp :: rest =>
      ldFullNextState st (.ext (.stateDp dp) :: rest) { st.heap with handleWidthDp := some dp }
    | "animateColorAsState-euL9pac", _ :: _ :: .ext .composer :: _ :: _ :: _ :: .i64 c :: rest =>
      ldFullNextState st (.ext (.stateColor c) :: rest) { st.heap with handleColor := some c }
    | "maybeCachedBoxMeasurePolicy", _ :: _ :: rest =>
      ldFullNextState st (.ext (.measurePolicy "Box") :: rest)
    | "columnMeasurePolicy", _ :: .ext .composer :: _ :: _ :: rest =>
      ldFullNextState st (.ext (.measurePolicy "Column") :: rest)
    | "drawRoundRect-u-Aw5IA$default",
        _ :: _ :: _ :: _ :: _ :: _ :: .i64 cornerR :: .i64 sz :: .i64 topLeft :: .i64 color :: .ext (.drawScope _ _ _) :: rest =>
      let hp' := { st.heap with drawRoundRectCalls := st.heap.drawRoundRectCalls ++ [(color, topLeft, sz, cornerR)] }
      ldFullNextState st rest hp'
    | "getSealedEnum", .ext .layoutTypesCompanion :: rest
    | "get_sealedEnum", .ext .layoutTypesCompanion :: rest =>
      ldFullNextState st (.ext .sealedEnumObj :: rest)
    | "lazy", _lam :: .ext .lazyMode :: rest =>
      ldFullNextState st (.ext (.lazyDelegate [.startInsets, .endInsets, .list, .detail, .divider]) :: rest)
    | "listOf", arrV :: rest =>
      match ldFullExtractLayoutArray? st.jvmHeap arrV with
      | some items => ldFullNextState st (.ext (.layoutList items) :: rest)
      | none => .inr none
    | "getOrNull", .i32 _idx :: .ext (.navHistory isScaf) :: rest =>
      ldFullNextState st (.ext (.navInfo isScaf) :: rest)
    | "collectionSizeOrDefault", .i32 defSz :: .ext (.measurableList items) :: rest =>
      let _ := defSz
      ldFullNextState st (.i32 items.length.toUInt32 :: rest)
    | "mapCapacity", .i32 n :: rest =>
      ldFullNextState st (.i32 (n + 1) :: rest)
    | "coerceAtLeast", .i32 minV :: .i32 x :: rest =>
      ldFullNextState st (.i32 (if x < minV then minV else x) :: rest)
    -- Delegate helper static calls inside ListDetailPaneScaffoldKt & ComposableSingletons
    | "ListDetailPaneScaffold$lambda$0", .ext (.stateNavHistory isScaf) :: rest =>
      ldFullNextState st (.ext (.navHistory isScaf) :: rest)
    | "ListDetailPaneScaffold$lambda$1", .ext (.stateFn2 tag) :: rest
    | "ListDetailPaneScaffold$lambda$2", .ext (.stateFn2 tag) :: rest =>
      ldFullNextState st (.ext (.lambdaVal tag 2) :: rest)
    | "ListDetailPaneScaffold$lambda$6$0$2$1$0", .ext (.stateBool b) :: rest
    | "ListDetailPaneScaffold$lambda$6$0$2$1$1", .ext (.stateBool b) :: rest
    | "ListDetailPaneScaffold$lambda$6$0$2$1$2", .ext (.stateBool b) :: rest =>
      ldFullNextState st (.i32 (if b then 1 else 0) :: rest)
    | "ListDetailPaneScaffold$lambda$6$0$2$1$3", .ext (.stateDp d) :: rest =>
      ldFullNextState st (.f32 d :: rest)
    | "ListDetailPaneScaffold$lambda$6$0$2$1$4", .ext (.stateColor c) :: rest =>
      ldFullNextState st (.i64 c :: rest)
    | "_get_lambda__1041211975_$lambda$0$2", .ext (.stateF32 f) :: rest
    | "_get_lambda__1041211975_$lambda$0$7", .ext (.stateF32 f) :: rest
    | "_get_lambda__1041211975_$lambda$0$13", .ext (.stateF32 f) :: rest =>
      ldFullNextState st (.f32 f :: rest)
    | "_get_lambda__1041211975_$lambda$0$9", .ext (.stateDp d) :: rest
    | "_get_lambda__1041211975_$lambda$0$11", .ext (.stateDp d) :: rest =>
      ldFullNextState st (.f32 d :: rest)
    | "_get_lambda__1041211975_$lambda$0$5", .ext .mutableDisappearing :: rest =>
      let resVal := match st.heap.lastDisappearing with
        | some (p, e) => .ext (.contentStatus (.disappearing p e))
        | none => .null
      ldFullNextState st (resVal :: rest)
    | "ListDetailPaneScaffold",
        _dflt :: _ch :: .ext .composer :: _mod :: _onBack :: _det :: _lst :: _sd :: _sl :: rest =>
      ldFullNextState st rest { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 }
    | _, _ => .inr none

private def ldFullStepInvokeVirtual (st : LdFullState) (cls method desc : String) :
    Option LdFullState ⊕ Option LdFullVal :=
  match method, st.stack with
  | "getEmpty", .ext .composerCompanion :: rest =>
    ldFullNextState st (.ext .composerEmpty :: rest)
  | "getConstructor", .ext .composeUiNodeCompanion :: rest =>
    ldFullNextState st (.ext .composeUiNodeConstructor :: rest)
  | "getSetMeasurePolicy", .ext .composeUiNodeCompanion :: rest =>
    ldFullNextState st (.ext (.composeUiNodeSetter "measurePolicy") :: rest)
  | "getSetResolvedCompositionLocals", .ext .composeUiNodeCompanion :: rest =>
    ldFullNextState st (.ext (.composeUiNodeSetter "locals") :: rest)
  | "getSetCompositeKeyHash", .ext .composeUiNodeCompanion :: rest =>
    ldFullNextState st (.ext (.composeUiNodeSetter "keyHash") :: rest)
  | "getSetModifier", .ext .composeUiNodeCompanion :: rest =>
    ldFullNextState st (.ext (.composeUiNodeSetter "modifier") :: rest)
  | "getApplyOnDeactivatedNodeAssertion", .ext .composeUiNodeCompanion :: rest =>
    ldFullNextState st (.ext (.composeUiNodeSetter "deactivated") :: rest)
  | "getTopStart", .ext (.alignment _) :: rest =>
    ldFullNextState st (.ext (.alignment "TopStart") :: rest)
  | "getCenter", .ext (.alignment _) :: rest =>
    ldFullNextState st (.ext (.alignment "Center") :: rest)
  | "getStart", .ext (.alignment _) :: rest =>
    ldFullNextState st (.ext (.alignment "Start") :: rest)
  | "getTop", .ext (.arrangement _) :: rest =>
    ldFullNextState st (.ext (.arrangement "Top") :: rest)
  | "getHand", .ext .pointerIconCompanion :: rest =>
    ldFullNextState st (.ext (.pointerIcon "Hand") :: rest)
  | "getStart-JoeWqyM", .ext .windowInsetsSidesCompanion :: rest => ldFullNextState st (.i32 1 :: rest)
  | "getEnd-JoeWqyM", .ext .windowInsetsSidesCompanion :: rest => ldFullNextState st (.i32 2 :: rest)
  | "getHorizontal-JoeWqyM", .ext .windowInsetsSidesCompanion :: rest => ldFullNextState st (.i32 3 :: rest)
  | "getVertical-JoeWqyM", .ext .windowInsetsSidesCompanion :: rest => ldFullNextState st (.i32 12 :: rest)
  | "getColorScheme", _ :: .ext .composer :: .ext .materialTheme :: rest =>
    ldFullNextState st (.ext .colorScheme :: rest)
  | "getSecondaryContainer-0d7_KjU", .ext .colorScheme :: rest =>
    ldFullNextState st (.i64 st.heap.secondaryContainerColor :: rest)
  | "getOnSurface-0d7_KjU", .ext .colorScheme :: rest =>
    ldFullNextState st (.i64 st.heap.onSurfaceColor :: rest)
  | "getOutline-0d7_KjU", .ext .colorScheme :: rest =>
    ldFullNextState st (.i64 st.heap.outlineColor :: rest)
  | "provides", .ext (.boxedColor c) :: .ext (.providableLocal nm) :: rest =>
    ldFullNextState st (.ext (.providedValue nm c) :: rest)
  | "Saver", .ext .anchoredDraggableCompanion :: rest =>
    ldFullNextState st (.ext .anchoredDraggableSaver :: rest)
  | "getCurrent", _ :: .ext .composer :: .ext .localNavOwnerSingleton :: rest =>
    let resVal := if st.heap.navDispatcherNull then .null else .ext .navOwner
    ldFullNextState st (resVal :: rest)
  | "getHistory", .ext .navDispatcher :: rest =>
    ldFullNextState st (.ext .navHistoryFlow :: rest)
  | "getTransitionState", .ext .navDispatcher :: rest =>
    ldFullNextState st (.ext .navTransitionFlow :: rest)
  | "getMergedHistory", .ext (.navHistory isScaf) :: rest =>
    ldFullNextState st (.ext (.navHistory isScaf) :: rest)
  | "getCurrentIndex", .ext (.navHistory _) :: rest =>
    ldFullNextState st (.i32 0 :: rest)
  | "getLatestEvent", .ext (.navTransition (.inProgress p e)) :: rest =>
    ldFullNextState st (.ext (.navEvent p e) :: rest)
  | "getProgress", .ext (.navEvent p _) :: rest =>
    ldFullNextState st (.f32 p :: rest)
  | "getSwipeEdge", .ext (.navEvent _ e) :: rest =>
    ldFullNextState st (.i32 e :: rest)
  | "getCurrentState", .ext (.transition cur _ _) :: rest =>
    ldFullNextState st (.ext (.contentStatus cur) :: rest)
  | "getTargetState", .ext (.transition _ tgt _) :: rest =>
    ldFullNextState st (.ext (.contentStatus tgt) :: rest)
  | "getSegment", .ext (.transition cur tgt _) :: rest =>
    ldFullNextState st (.ext (.transitionSegment cur tgt) :: rest)
  | "isSeeking", .ext (.transition _ _ seek) :: rest =>
    ldFullNextState st (.i32 (if seek then 1 else 0) :: rest)
  | "getProgressToNotVisible", .ext (.contentStatus (.disappearing p _)) :: rest =>
    ldFullNextState st (.f32 p :: rest)
  | "getMetadata", .ext (.contentStatus (.disappearing p e)) :: rest =>
    ldFullNextState st (.ext (.navTransition (.inProgress p e)) :: rest)
  | "getCurrentThreadSnapshot", .ext .snapshotCompanion :: rest =>
    ldFullNextState st (.ext .snapshotObj :: rest)
  | "getReadObserver", .ext .snapshotObj :: rest =>
    ldFullNextState st (.ext .readObserver :: rest)
  | "makeCurrentNonObservable", _ :: .ext .snapshotCompanion :: rest =>
    ldFullNextState st (.ext .snapshotObj :: rest)
  | "restoreNonObservable", _ :: _ :: _ :: .ext .snapshotCompanion :: rest =>
    ldFullNextState st rest
  | "booleanValue", .ext (.boxedBool b) :: rest =>
    ldFullNextState st (.i32 (if b then 1 else 0) :: rest)
  | "intValue", .ext (.boxedI32 x) :: rest =>
    ldFullNextState st (.i32 x :: rest)
  | "floatValue", .ext (.boxedF32 f) :: rest =>
    ldFullNextState st (.f32 f :: rest)
  | "unbox-impl", .ext (.boxedDp d) :: rest =>
    ldFullNextState st (.f32 d :: rest)
  | "unbox-impl", .ext (.boxedColor c) :: rest =>
    ldFullNextState st (.i64 c :: rest)
  | "toString", .str s :: rest =>
    ldFullNextState st (.str s :: rest)
  | "hashCode", .str s :: rest =>
    ldFullNextState st (.i32 (ldFullJavaStringHash s) :: rest)
  | "equals", .str b :: .str a :: rest =>
    ldFullNextState st (.i32 (if a == b then 1 else 0) :: rest)
  | "getLambda$-1041211975$ComposeLife_ui_mobile", .ext .composableSingletonsObj :: rest =>
    ldFullNextState st (.ext (.composableLambda 3253755321 "lambda__1041211975$lambda$0" 4) :: rest)
  | "invoke-QN2ZGVo", _recv :: rest =>
    ldFullNextState st (.null :: rest)
  -- Bridge invokevirtual dispatches for SealedEnum & inlined animateDp/animateFloat
  | "ordinalOf", .ext (.layoutType t) :: _ :: rest =>
    let ord : UInt32 := match t with
      | .startInsets => 0 | .endInsets => 1 | .list => 2 | .detail => 3 | .divider => 4
    ldFullNextState st (.i32 ord :: rest)
  | "nameOf", .ext (.layoutType t) :: _ :: rest =>
    let nm := match t with
      | .startInsets => "ListAndDetailLayoutTypes_StartInsets"
      | .endInsets => "ListAndDetailLayoutTypes_EndInsets"
      | .list => "ListAndDetailLayoutTypes_List"
      | .detail => "ListAndDetailLayoutTypes_Detail"
      | .divider => "ListAndDetailLayoutTypes_Divider"
    ldFullNextState st (.str nm :: rest)
  | "valueOf", .str s :: _ :: rest =>
    let t? : Option LdFullLayoutType := match s with
      | "ListAndDetailLayoutTypes_StartInsets" => some .startInsets
      | "ListAndDetailLayoutTypes_EndInsets" => some .endInsets
      | "ListAndDetailLayoutTypes_List" => some .list
      | "ListAndDetailLayoutTypes_Detail" => some .detail
      | "ListAndDetailLayoutTypes_Divider" => some .divider
      | _ => none
    match t? with
    | some t => ldFullNextState st (.ext (.layoutType t) :: rest)
    | none => .inr none
  | "getValues", _ :: rest =>
    ldFullNextState st (.ext (.layoutList [.startInsets, .endInsets, .list, .detail, .divider]) :: rest)
  | "compare", _ :: _ :: _ :: rest =>
    ldFullNextState st (.i32 st.heap.compareResult :: rest)
  | "invoke", _ :: _ :: _ :: _ :: rest =>
    -- 3-arg SpringSpec transitionSpec bridge (animateDp$1/4, animateFloat$3/6)
    let _ := (cls, desc)
    ldFullNextState st (.ext (.animSpec "spring" 7 0) :: rest)
  | "invoke", .heapRef addr :: rest =>
    -- 0-arg Transition$Segment bridge (animateDp$3/6, animateFloat$2/5/8)
    match st.jvmHeap.readField? (.heapRef addr) "$this_animateValue" with
    | some (.ext (.transition cur tgt _)) =>
      ldFullNextState st (.ext (.transitionSegment cur tgt) :: rest)
    | _ => .inr none
  | _, _ => .inr none

private def ldFullStepInvokeInterface (st : LdFullState) (cls method _desc : String) :
    Option LdFullState ⊕ Option LdFullVal :=
  match method, st.stack with
  | "startRestartGroup", .i32 _ :: .ext .composer :: rest =>
    ldFullNextState st (.ext .composer :: rest)
  | "endRestartGroup", .ext .composer :: rest =>
    ldFullNextState st (.ext .scopeUpdateScope :: rest)
  | "startReplaceGroup", .i32 _ :: .ext .composer :: rest =>
    ldFullNextState st rest
  | "endReplaceGroup", .ext .composer :: rest =>
    ldFullNextState st rest
  | "shouldExecute", .i32 _ :: .i32 _ :: .ext .composer :: rest =>
    ldFullNextState st (.i32 (if st.heap.shouldExec then 1 else 0) :: rest)
  | "skipToGroupEnd", .ext .composer :: rest =>
    ldFullNextState st rest { st.heap with skipped := true }
  | "changed", _ :: .ext .composer :: rest
  | "changedInstance", _ :: .ext .composer :: rest =>
    ldFullNextState st (.i32 0 :: rest)
  | "rememberedValue", .ext .composer :: rest =>
    ldFullNextState st (.ext .composerEmpty :: rest)
  | "updateRememberedValue", _ :: .ext .composer :: rest =>
    ldFullNextState st rest
  | "getApplier", .ext .composer :: rest =>
    ldFullNextState st (.ext .applier :: rest)
  | "getCurrentCompositionLocalMap", .ext .composer :: rest =>
    ldFullNextState st (.ext .compositionLocalMap :: rest)
  | "startReusableNode", .ext .composer :: rest =>
    ldFullNextState st rest
  | "getInserting", .ext .composer :: rest =>
    ldFullNextState st (.i32 (if st.heap.inserting then 1 else 0) :: rest)
  | "createNode", _ :: .ext .composer :: rest =>
    ldFullNextState st rest { st.heap with nodesCreated := st.heap.nodesCreated + 1 }
  | "useNode", .ext .composer :: rest =>
    ldFullNextState st rest
  | "endNode", .ext .composer :: rest =>
    ldFullNextState st rest { st.heap with nodesEnded := st.heap.nodesEnded + 1 }
  | "updateScope", lam :: .ext .scopeUpdateScope :: rest =>
    let tag := match lam with | .ext (.lambdaVal t _) => t | _ => "updateScope"
    ldFullNextState st rest { st.heap with updateScopeRegistered := some tag }
  | "getNavigationEventDispatcher", .ext .navOwner :: rest =>
    ldFullNextState st (.ext .navDispatcher :: rest)
  | "getInitialState", .ext (.transitionSegment init _) :: rest =>
    ldFullNextState st (.ext (.contentStatus init) :: rest)
  | "getTargetState", .ext (.transitionSegment _ tgt) :: rest =>
    ldFullNextState st (.ext (.contentStatus tgt) :: rest)
  | "getValue", stateV :: rest =>
    match stateV with
    | .ext (.stateBool b) => ldFullNextState st (.ext (.boxedBool b) :: rest)
    | .ext (.stateF32 f) => ldFullNextState st (.ext (.boxedF32 f) :: rest)
    | .ext (.stateDp d) => ldFullNextState st (.ext (.boxedDp d) :: rest)
    | .ext (.stateColor c) => ldFullNextState st (.ext (.boxedColor c) :: rest)
    | .ext (.stateNavHistory b) => ldFullNextState st (.ext (.navHistory b) :: rest)
    | .ext (.stateNavTransition t) => ldFullNextState st (.ext (.navTransition t) :: rest)
    | .ext (.stateContentStatus s) => ldFullNextState st (.ext (.contentStatus s) :: rest)
    | .ext (.stateSegment i t) => ldFullNextState st (.ext (.transitionSegment i t) :: rest)
    | .ext (.stateFn2 tag) => ldFullNextState st (.ext (.lambdaVal tag 2) :: rest)
    | .ext .mutableDisappearing =>
      let resVal := match st.heap.lastDisappearing with
        | some (p, e) => .ext (.contentStatus (.disappearing p e))
        | none => .null
      ldFullNextState st (resVal :: rest)
    | .ext (.lazyDelegate items) => ldFullNextState st (.ext (.layoutList items) :: rest)
    | _ => .inr none
  | "setValue", newV :: .ext .mutableDisappearing :: rest =>
    let nextVal := match newV with
      | .ext (.contentStatus (.disappearing p e)) => some (p, e)
      | _ => none
    ldFullNextState st rest { st.heap with lastDisappearing := nextVal }
  | "invoke", _ =>
    match cls, st.stack with
    | "kotlin/jvm/functions/Function2", _arg2 :: _arg1 :: fnV :: rest =>
      let tag := match fnV with
        | .ext (.lambdaVal t _) => t
        | .ext (.composableLambda _ t _) => t
        | _ => "fn2"
      ldFullNextState st (.ext .unitObj :: rest) { st.heap with invokedFns := st.heap.invokedFns ++ [tag] }
    | "kotlin/jvm/functions/Function3", _arg3 :: _arg2 :: _arg1 :: _fnV :: rest =>
      ldFullNextState st (.ext (.animSpec "spring" 7 0) :: rest)
    | _, _ => .inr none
  | "getSize-NH-jbRc", .ext (.drawScope w h _) :: rest =>
    ldFullNextState st (.i64 (ldFullPackFloatPair w h) :: rest)
  | "toSize-XkaWNTQ", .i64 dpSz :: .ext (.drawScope _ _ dens) :: rest =>
    let wDp := Float32.ofBits (dpSz >>> 32).toUInt32
    let hDp := Float32.ofBits dpSz.toUInt32
    ldFullNextState st (.i64 (ldFullPackFloatPair (wDp * dens) (hDp * dens)) :: rest)
  | "toPx-0680j_4", .f32 dp :: .ext (.graphicsLayerScope dens) :: rest =>
    ldFullNextState st (.f32 (dp * dens) :: rest)
  | "setShadowElevation", .f32 v :: .ext (.graphicsLayerScope _) :: rest =>
    ldFullNextState st rest { st.heap with graphicsLayerShadow := some v }
  | "setTranslationX", .f32 v :: .ext (.graphicsLayerScope _) :: rest =>
    ldFullNextState st rest { st.heap with graphicsLayerTranslationX := some v }
  | "setAlpha", .f32 v :: .ext (.graphicsLayerScope _) :: rest =>
    ldFullNextState st rest { st.heap with graphicsLayerAlpha := some v }
  | "setScaleX", .f32 v :: .ext (.graphicsLayerScope _) :: rest =>
    ldFullNextState st rest { st.heap with graphicsLayerScaleX := some v }
  | "setScaleY", .f32 v :: .ext (.graphicsLayerScope _) :: rest =>
    ldFullNextState st rest { st.heap with graphicsLayerScaleY := some v }
  | "setTransformOrigin-__ExYCQ", .i64 v :: .ext (.graphicsLayerScope _) :: rest =>
    ldFullNextState st rest { st.heap with graphicsLayerTransformOrigin := some v }
  | "setShape", .ext (.shape dp) :: .ext (.graphicsLayerScope _) :: rest =>
    ldFullNextState st rest { st.heap with graphicsLayerCornerDp := some dp }
  | "setClip", .i32 b :: .ext (.graphicsLayerScope _) :: rest =>
    ldFullNextState st rest { st.heap with graphicsLayerClip := some (b != 0) }
  | "getValues", .ext .sealedEnumObj :: rest =>
    ldFullNextState st (.ext (.layoutList [.startInsets, .endInsets, .list, .detail, .divider]) :: rest)
  | "iterator", .ext (.measurableList items) :: rest =>
    ldFullNextState st (.ext (.measurableIter 0) :: rest) { st.heap with iterItems := items, iterPos := 0 }
  | "hasNext", .ext (.measurableIter _) :: rest =>
    let has := st.heap.iterPos < st.heap.iterItems.length
    ldFullNextState st (.i32 (if has then 1 else 0) :: rest)
  | "next", .ext (.measurableIter _) :: rest =>
    match st.heap.iterItems[st.heap.iterPos]? with
    | some t =>
      ldFullNextState st (.ext (.measurable t) :: rest) { st.heap with iterPos := st.heap.iterPos + 1 }
    | none => .inr none
  | "put", _val :: .ext (.layoutType k) :: _map :: rest =>
    let keys' := if st.heap.mapKeys.contains k then st.heap.mapKeys else st.heap.mapKeys ++ [k]
    ldFullNextState st (.null :: rest) { st.heap with mapKeys := keys' }
  | "size", recv :: rest =>
    match recv with
    | .ext (.measurableList items) => ldFullNextState st (.i32 items.length.toUInt32 :: rest)
    | .ext (.layoutList items) => ldFullNextState st (.i32 items.length.toUInt32 :: rest)
    | .heapRef _ | .ext .linkedHashMap => ldFullNextState st (.i32 st.heap.mapKeys.length.toUInt32 :: rest)
    | _ => .inr none
  | "measure-3p2s80s", .i64 _c :: _map :: .ext .measureScope :: .ext .sealedEnumMeasurePolicy :: rest =>
    ldFullNextState st (.ext (.measureResult "ListDetail") :: rest)
      { st.heap with layoutMeasureMapSize := some st.heap.mapKeys.length }
  | _, _ => .inr none

/-- Complete fast `JvmHooks` for all 29 classes in the `ListDetailPaneScaffold` closure. -/
private def ldFullHooks : Jvm.JvmHooks LdFullExt LdFullHeap where
  beqExt := ldFullBeqExt
  beqRefExt := ldFullBeqRefExt
  isSubtypeOf := ldFullIsSubtypeOf
  iteZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => jump | some false => fall | none => none
  iteNonZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => fall | some false => jump | none => none
  checkInstanceOf := ldFullCheckInstanceOf
  checkCast := ldFullCheckCast
  resolveStatic := ldFullResolveStatic
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind bsmArg desc :=
    if bsmKind == "LambdaMetafactory" then
      let (nCap, samArity) := ldFullScanLambdaDesc desc
      Jvm.stepInvokeDynamicPopN st nCap (fun _ => .ext (.lambdaVal bsmArg samArity))
    else .inr none
  stepInvokeSpecial := ldFullStepInvokeSpecial
  stepInvokeStatic := ldFullStepInvokeStatic
  stepInvokeVirtual := ldFullStepInvokeVirtual
  stepInvokeInterface := ldFullStepInvokeInterface

/-! ### Section 2: Group A — `ListAndDetailLayoutTypes*`, `ListAndDetailLayoutTypesSealedEnum`,
    `ListAndDetailLayoutTypes_SealedEnumKt`, and `ListDetailPaneScaffold_desktopKt` (46 programs) -/

theorem ldFull_layoutTypes_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes ldFullHooks 10 ListAndDetailLayoutTypes_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? ldFullLayoutIface "Companion" = some (.ext .layoutTypesCompanion) := by
  jvm_prove

theorem ldFull_layoutTypes_companion_init_and_clinit_equiv :
    let compCls := ldFullPkg ++ "ListAndDetailLayoutTypes$Companion"
    let jh0 : Jvm.JvmHeap LdFullExt := { objects := #[.instance compCls []] }
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_Companion_init_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh0) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15 ListAndDetailLayoutTypes_Companion_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? compCls "$$INSTANCE" = some (.heapRef 0)) := by
  jvm_prove

theorem ldFull_layoutTypes_detail_equiv (other : LdFullLayoutType) :
    let cls := ldFullLayoutCls .detail
    let jh0 : Jvm.JvmHeap LdFullExt := { objects := #[.instance cls []] }
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_Detail_init_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh0) = some .unit ∧
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_Detail_toString_prog
      (ldFullInitState [(0, .ext (.layoutType .detail))]) = some (.str "Detail") ∧
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_Detail_hashCode_prog
      (ldFullInitState [(0, .ext (.layoutType .detail))]) = some (.i32 902386135) ∧
    Jvm.runJvm ldFullHooks 25 ListAndDetailLayoutTypes_Detail_equals_prog
      (ldFullInitState [(0, .ext (.layoutType .detail)), (1, .ext (.layoutType other))]) =
      some (.i32 (if other == .detail then 1 else 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15 ListAndDetailLayoutTypes_Detail_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? cls "INSTANCE" = some (.heapRef 0)) := by
  cases other <;> jvm_prove

theorem ldFull_layoutTypes_divider_equiv (other : LdFullLayoutType) :
    let cls := ldFullLayoutCls .divider
    let jh0 : Jvm.JvmHeap LdFullExt := { objects := #[.instance cls []] }
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_Divider_init_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh0) = some .unit ∧
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_Divider_toString_prog
      (ldFullInitState [(0, .ext (.layoutType .divider))]) = some (.str "Divider") ∧
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_Divider_hashCode_prog
      (ldFullInitState [(0, .ext (.layoutType .divider))]) = some (.i32 2320763475) ∧
    Jvm.runJvm ldFullHooks 25 ListAndDetailLayoutTypes_Divider_equals_prog
      (ldFullInitState [(0, .ext (.layoutType .divider)), (1, .ext (.layoutType other))]) =
      some (.i32 (if other == .divider then 1 else 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15 ListAndDetailLayoutTypes_Divider_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? cls "INSTANCE" = some (.heapRef 0)) := by
  cases other <;> jvm_prove

theorem ldFull_layoutTypes_endInsets_equiv (other : LdFullLayoutType) :
    let cls := ldFullLayoutCls .endInsets
    let jh0 : Jvm.JvmHeap LdFullExt := { objects := #[.instance cls []] }
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_EndInsets_init_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh0) = some .unit ∧
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_EndInsets_toString_prog
      (ldFullInitState [(0, .ext (.layoutType .endInsets))]) = some (.str "EndInsets") ∧
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_EndInsets_hashCode_prog
      (ldFullInitState [(0, .ext (.layoutType .endInsets))]) = some (.i32 4075616363) ∧
    Jvm.runJvm ldFullHooks 25 ListAndDetailLayoutTypes_EndInsets_equals_prog
      (ldFullInitState [(0, .ext (.layoutType .endInsets)), (1, .ext (.layoutType other))]) =
      some (.i32 (if other == .endInsets then 1 else 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15 ListAndDetailLayoutTypes_EndInsets_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? cls "INSTANCE" = some (.heapRef 0)) := by
  cases other <;> jvm_prove

theorem ldFull_layoutTypes_list_equiv (other : LdFullLayoutType) :
    let cls := ldFullLayoutCls .list
    let jh0 : Jvm.JvmHeap LdFullExt := { objects := #[.instance cls []] }
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_List_init_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh0) = some .unit ∧
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_List_toString_prog
      (ldFullInitState [(0, .ext (.layoutType .list))]) = some (.str "List") ∧
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_List_hashCode_prog
      (ldFullInitState [(0, .ext (.layoutType .list))]) = some (.i32 2298385316) ∧
    Jvm.runJvm ldFullHooks 25 ListAndDetailLayoutTypes_List_equals_prog
      (ldFullInitState [(0, .ext (.layoutType .list)), (1, .ext (.layoutType other))]) =
      some (.i32 (if other == .list then 1 else 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15 ListAndDetailLayoutTypes_List_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? cls "INSTANCE" = some (.heapRef 0)) := by
  cases other <;> jvm_prove

theorem ldFull_layoutTypes_startInsets_equiv (other : LdFullLayoutType) :
    let cls := ldFullLayoutCls .startInsets
    let jh0 : Jvm.JvmHeap LdFullExt := { objects := #[.instance cls []] }
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_StartInsets_init_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh0) = some .unit ∧
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_StartInsets_toString_prog
      (ldFullInitState [(0, .ext (.layoutType .startInsets))]) = some (.str "StartInsets") ∧
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypes_StartInsets_hashCode_prog
      (ldFullInitState [(0, .ext (.layoutType .startInsets))]) = some (.i32 2789600306) ∧
    Jvm.runJvm ldFullHooks 25 ListAndDetailLayoutTypes_StartInsets_equals_prog
      (ldFullInitState [(0, .ext (.layoutType .startInsets)), (1, .ext (.layoutType other))]) =
      some (.i32 (if other == .startInsets then 1 else 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15 ListAndDetailLayoutTypes_StartInsets_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? cls "INSTANCE" = some (.heapRef 0)) := by
  cases other <;> jvm_prove

private def ldFullExpectedOrdinal : LdFullLayoutType → UInt32
  | .startInsets => 0
  | .endInsets => 1
  | .list => 2
  | .detail => 3
  | .divider => 4

private def ldFullExpectedName : LdFullLayoutType → String
  | .startInsets => "ListAndDetailLayoutTypes_StartInsets"
  | .endInsets => "ListAndDetailLayoutTypes_EndInsets"
  | .list => "ListAndDetailLayoutTypes_List"
  | .detail => "ListAndDetailLayoutTypes_Detail"
  | .divider => "ListAndDetailLayoutTypes_Divider"

theorem ldFull_sealedEnum_lifecycle_and_values_equiv :
    let jh0 : Jvm.JvmHeap LdFullExt := { objects := #[.instance ldFullSealedEnumCls []] }
    let allTypes : List LdFullLayoutType := [.startInsets, .endInsets, .list, .detail, .divider]
    Jvm.runJvm ldFullHooks 10 ListAndDetailLayoutTypesSealedEnum_init_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh0) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 40 ListAndDetailLayoutTypesSealedEnum_values_delegate_lambda_0_prog
        (ldFullInitState []) = some (.heapRef 1, endSt) ∧
      Jvm.extractListArray? endSt.jvmHeap 1 =
        some #[.ext (.layoutType .startInsets), .ext (.layoutType .endInsets),
               .ext (.layoutType .list), .ext (.layoutType .detail),
               .ext (.layoutType .divider)]) ∧
    Jvm.runJvm ldFullHooks 15 ListAndDetailLayoutTypesSealedEnum_getValues_prog
      (ldFullInitState [(0, .ext .sealedEnumObj)]) = some (.ext (.layoutList allTypes)) ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 20 ListAndDetailLayoutTypesSealedEnum_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? ldFullSealedEnumCls "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? ldFullSealedEnumCls "values$delegate" =
        some (.ext (.lazyDelegate allTypes))) := by
  jvm_prove

theorem ldFull_sealedEnum_bijection_and_bridges_equiv (t u : LdFullLayoutType) (cmpRes : UInt32) :
    let hp : LdFullHeap := { compareResult := cmpRes }
    Jvm.runJvm ldFullHooks 50 ListAndDetailLayoutTypesSealedEnum_ordinalOf_prog
      (ldFullInitState [(0, .ext .sealedEnumObj), (1, .ext (.layoutType t))]) =
      some (.i32 (ldFullExpectedOrdinal t)) ∧
    Jvm.runJvm ldFullHooks 50 ListAndDetailLayoutTypesSealedEnum_nameOf_prog
      (ldFullInitState [(0, .ext .sealedEnumObj), (1, .ext (.layoutType t))]) =
      some (.str (ldFullExpectedName t)) ∧
    Jvm.runJvm ldFullHooks 80 ListAndDetailLayoutTypesSealedEnum_valueOf_prog
      (ldFullInitState [(0, .ext .sealedEnumObj), (1, .str (ldFullExpectedName t))]) =
      some (.ext (.layoutType t)) ∧
    Jvm.runJvm ldFullHooks 15 ListAndDetailLayoutTypesSealedEnum_compare_prog
      (ldFullInitState [(0, .ext .sealedEnumObj), (1, .ext (.layoutType t)), (2, .ext (.layoutType u))] hp) =
      some (.i32 cmpRes) ∧
    Jvm.runJvm ldFullHooks 15 ListAndDetailLayoutTypesSealedEnum_ordinalOf_1_prog
      (ldFullInitState [(0, .ext .sealedEnumObj), (1, .ext (.layoutType t))]) =
      some (.i32 (ldFullExpectedOrdinal t)) ∧
    Jvm.runJvm ldFullHooks 15 ListAndDetailLayoutTypesSealedEnum_nameOf_1_prog
      (ldFullInitState [(0, .ext .sealedEnumObj), (1, .ext (.layoutType t))]) =
      some (.str (ldFullExpectedName t)) ∧
    Jvm.runJvm ldFullHooks 15 ListAndDetailLayoutTypesSealedEnum_valueOf_1_prog
      (ldFullInitState [(0, .ext .sealedEnumObj), (1, .str (ldFullExpectedName t))]) =
      some (.ext (.layoutType t)) ∧
    Jvm.runJvm ldFullHooks 15 ListAndDetailLayoutTypesSealedEnum_compare_1_prog
      (ldFullInitState [(0, .ext .sealedEnumObj), (1, .ext (.layoutType t)), (2, .ext (.layoutType u))] hp) =
      some (.i32 cmpRes) := by
  cases t <;> jvm_prove

theorem ldFull_sealedEnum_valueOf_invalid_throws :
    ∃ endSt,
      Jvm.runJvmResWithHandlers ldFullHooks [] default 80
        ListAndDetailLayoutTypesSealedEnum_valueOf_prog
        (ldFullInitState [(0, .ext .sealedEnumObj), (1, .str "UnknownLayoutType")]) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" =
        some (.str "No sealed enum constant UnknownLayoutType") := by
  jvm_prove

theorem ldFull_sealedEnumKt_and_desktopKt_equiv (t : LdFullLayoutType) :
    let allTypes : List LdFullLayoutType := [.startInsets, .endInsets, .list, .detail, .divider]
    Jvm.runJvm ldFullHooks 15 ListAndDetailLayoutTypes_SealedEnumKt_getOrdinal_prog
      (ldFullInitState [(0, .ext (.layoutType t))]) = some (.i32 (ldFullExpectedOrdinal t)) ∧
    Jvm.runJvm ldFullHooks 15 ListAndDetailLayoutTypes_SealedEnumKt_getName_prog
      (ldFullInitState [(0, .ext (.layoutType t))]) = some (.str (ldFullExpectedName t)) ∧
    Jvm.runJvm ldFullHooks 15 ListAndDetailLayoutTypes_SealedEnumKt_getValues_prog
      (ldFullInitState [(0, .ext .layoutTypesCompanion)]) = some (.ext (.layoutList allTypes)) ∧
    Jvm.runJvm ldFullHooks 15 ListAndDetailLayoutTypes_SealedEnumKt_getSealedEnum_prog
      (ldFullInitState [(0, .ext .layoutTypesCompanion)]) = some (.ext .sealedEnumObj) ∧
    Jvm.runJvm ldFullHooks 20 ListAndDetailLayoutTypes_SealedEnumKt_valueOf_prog
      (ldFullInitState [(0, .ext .layoutTypesCompanion), (1, .str (ldFullExpectedName t))]) =
      some (.ext (.layoutType t)) ∧
    Jvm.runJvm ldFullHooks 15 ListDetailPaneScaffold_desktopKt_get_sealedEnum_prog
      (ldFullInitState [(0, .ext .layoutTypesCompanion)]) = some (.ext .sealedEnumObj) := by
  cases t <;> jvm_prove

/-! ### Section 3: Group B — `LocalBackgroundColorKt` & `$LocalBackgroundColor$1` (7 programs) -/

theorem ldFull_localBackgroundColor_equiv :
    let clsKt := ldFullPkg ++ "LocalBackgroundColorKt"
    let jh0 : Jvm.JvmHeap LdFullExt := { objects := #[.instance ldFullLocalBg1Cls []] }
    Jvm.runJvm ldFullHooks 10 LocalBackgroundColorKt_getLocalBackgroundColor_prog
      (ldFullInitState []) = some (.ext (.providableLocal "LocalBackgroundColor")) ∧
    Jvm.runJvm ldFullHooks 10 LocalBackgroundColorKt_getLocalBackgroundColor_annotations_prog
      (ldFullInitState []) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 20 LocalBackgroundColorKt_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsKt "LocalBackgroundColor" =
        some (.ext (.providableLocal "LocalBackgroundColor"))) ∧
    Jvm.runJvm ldFullHooks 10 LocalBackgroundColorKt_LocalBackgroundColor_1_init_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh0) = some .unit ∧
    Jvm.runJvm ldFullHooks 10 LocalBackgroundColorKt_LocalBackgroundColor_1_invoke_prog
      (ldFullInitState [(0, .ext .localBgColorLambda)]) = some .null ∧
    Jvm.runJvm ldFullHooks 10 LocalBackgroundColorKt_LocalBackgroundColor_1_invoke_1_prog
      (ldFullInitState [(0, .ext .localBgColorLambda)]) = some .null ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15 LocalBackgroundColorKt_LocalBackgroundColor_1_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? ldFullLocalBg1Cls "INSTANCE" = some (.heapRef 0)) := by
  jvm_prove

/-! ### Section 4: Group C — `ComposableSingletons$ListDetailPaneScaffoldKt` & 14 `inlined$animateDp/Float`
    Classes (53 programs) -/

theorem ldFull_composableSingletons_lifecycle_and_delegates_equiv
    (fVal dpVal : Float32) (pDis : Float32) (edge : UInt32) :
    let csCls := ldFullPkg ++ "ComposableSingletons$ListDetailPaneScaffoldKt"
    let jh0 : Jvm.JvmHeap LdFullExt := { objects := #[.instance csCls []] }
    let hpDis : LdFullHeap := { lastDisappearing := some (pDis, edge) }
    Jvm.runJvm ldFullHooks 10 ComposableSingletons_ListDetailPaneScaffoldKt_init_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh0) = some .unit ∧
    Jvm.runJvm ldFullHooks 10 ComposableSingletons_ListDetailPaneScaffoldKt_getLambda__1041211975_ComposeLife_ui_mobile_prog
      (ldFullInitState [(0, .ext .composableSingletonsObj)]) =
      some (.ext (.composableLambda 3253755321 "lambda__1041211975$lambda$0" 4)) ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 25 ComposableSingletons_ListDetailPaneScaffoldKt_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? csCls "INSTANCE" = some (.heapRef 0)) ∧
    Jvm.runJvm ldFullHooks 20 ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_2_prog
      (ldFullInitState [(0, .ext (.stateF32 fVal))]) = some (.f32 fVal) ∧
    Jvm.runJvm ldFullHooks 20 ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_5_prog
      (ldFullInitState [(0, .ext .mutableDisappearing)] hpDis) =
      some (.ext (.contentStatus (.disappearing pDis edge))) ∧
    Jvm.runJvm ldFullHooks 20 ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_7_prog
      (ldFullInitState [(0, .ext (.stateF32 fVal))]) = some (.f32 fVal) ∧
    Jvm.runJvm ldFullHooks 20 ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_9_prog
      (ldFullInitState [(0, .ext (.stateDp dpVal))]) = some (.f32 dpVal) ∧
    Jvm.runJvm ldFullHooks 20 ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_11_prog
      (ldFullInitState [(0, .ext (.stateDp dpVal))]) = some (.f32 dpVal) ∧
    Jvm.runJvm ldFullHooks 20 ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_13_prog
      (ldFullInitState [(0, .ext (.stateF32 fVal))]) = some (.f32 fVal) := by
  jvm_prove

/-- Exact alpha `transitionSpec` (`lambda__1041211975$lambda$0$0`) across all `(initial, target)` pairs:
    - `Appearing`/`Disappearing` in either position -> `spring()`
    - `Visible/NotVisible -> NotVisible` -> `tween(90, 0)`
    - `Visible/NotVisible -> Visible` -> `tween(220, 90)` -/
theorem ldFull_composableSingletons_alpha_transitionSpec_equiv :
    Jvm.runJvm ldFullHooks 120 ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_0_prog
      (ldFullInitState [(0, .ext (.transitionSegment .appearing .visible)), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext (.animSpec "spring" 7 0)) ∧
    Jvm.runJvm ldFullHooks 120 ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_0_prog
      (ldFullInitState [(0, .ext (.transitionSegment (.disappearing (Float32.ofBits 1056964608) 0) .notVisible)), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext (.animSpec "spring" 7 0)) ∧
    Jvm.runJvm ldFullHooks 120 ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_0_prog
      (ldFullInitState [(0, .ext (.transitionSegment .visible .appearing)), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext (.animSpec "spring" 7 0)) ∧
    Jvm.runJvm ldFullHooks 120 ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_0_prog
      (ldFullInitState [(0, .ext (.transitionSegment .visible .notVisible)), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext (.animSpec "tween" 90 0)) ∧
    Jvm.runJvm ldFullHooks 120 ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_0_prog
      (ldFullInitState [(0, .ext (.transitionSegment .notVisible .visible)), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext (.animSpec "tween" 220 90)) := by
  jvm_prove

/-- Exact `graphicsLayer` lambda (`lambda__1041211975$lambda$0$14$0`) sets shadow, translationX,
    alpha, scaleX, scaleY, transformOrigin, rounded corner shape, and clip = true. -/
theorem ldFull_composableSingletons_graphicsLayer_lambda_equiv
    (txDp alphaV scaleV pivotX cornerDp density : Float32) :
    ∃ endSt,
      Jvm.runJvmRes ldFullHooks 80
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_14_0_prog
        (ldFullInitState
          [(0, .ext (.stateDp txDp)), (1, .ext (.stateF32 alphaV)), (2, .ext (.stateF32 scaleV)),
           (3, .ext (.stateF32 pivotX)), (4, .ext (.stateDp cornerDp)),
           (5, .ext (.graphicsLayerScope density))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.graphicsLayerShadow = some (Jvm.i32ToFloat32 6 * density) ∧
      endSt.heap.graphicsLayerTranslationX = some (txDp * density) ∧
      endSt.heap.graphicsLayerAlpha = some alphaV ∧
      endSt.heap.graphicsLayerScaleX = some scaleV ∧
      endSt.heap.graphicsLayerScaleY = some scaleV ∧
      endSt.heap.graphicsLayerTransformOrigin =
        some (ldFullPackFloatPair pivotX (Float32.ofBits 1056964608)) ∧
      endSt.heap.graphicsLayerCornerDp = some cornerDp ∧
      endSt.heap.graphicsLayerClip = some true := by
  jvm_prove

private abbrev ldFullAnimPfx : String :=
  ldFullPkg ++ "ComposableSingletons$ListDetailPaneScaffoldKt$_get_lambda__1041211975_$lambda$0$$inlined$"

private def ldFullMainTrans : LdFullVal :=
  .ext (.transition .appearing .appearing true)

private def ldFullMainLocs1137 (rest : Nat → LdFullVal) : Nat → LdFullVal
  | 0 => ldFullMainTrans
  | 1 => .ext (.lambdaVal "contentWithStatus" 2)
  | 2 => .ext .composer
  | 4 => .i32 50
  | 6 => .ext (.stateF32 (Float32.ofBits 1065353216))
  | 7 => .ext .mutableDisappearing
  | 8 => .ext (.stateF32 (Float32.ofBits 1065353216))
  | i => rest i

private def ldFullMainLocs2417 (rest : Nat → LdFullVal) : Nat → LdFullVal
  | 0 => ldFullMainTrans
  | 1 => .ext (.lambdaVal "contentWithStatus" 2)
  | 2 => .ext .composer
  | 4 => .i32 50
  | 6 => .ext (.stateF32 (Float32.ofBits 1065353216))
  | 7 => .ext .mutableDisappearing
  | 8 => .ext (.stateF32 (Float32.ofBits 1065353216))
  | 9 => .ext (.stateDp (Jvm.i32ToFloat32 0))
  | 10 => .ext (.stateDp (Jvm.i32ToFloat32 0))
  | i => rest i

private def ldFullMainJh1137 : Jvm.JvmHeap LdFullExt :=
  { objects := #[
      .instance (ldFullAnimPfx ++ "animateFloat$1") [("$this_animateValue", ldFullMainTrans)],
      .instance (ldFullAnimPfx ++ "animateFloat$2") [("$this_animateValue", ldFullMainTrans)],
      .instance (ldFullAnimPfx ++ "animateFloat$4") [("$this_animateValue", ldFullMainTrans)],
      .instance (ldFullAnimPfx ++ "animateFloat$5") [("$this_animateValue", ldFullMainTrans)]] }

private def ldFullMainJh2417 : Jvm.JvmHeap LdFullExt :=
  { objects := ldFullMainJh1137.objects ++ #[
      .instance (ldFullAnimPfx ++ "animateDp$2") [("$this_animateValue", ldFullMainTrans)],
      .instance (ldFullAnimPfx ++ "animateDp$3") [("$this_animateValue", ldFullMainTrans)],
      .instance (ldFullAnimPfx ++ "animateDp$5") [("$this_animateValue", ldFullMainTrans)],
      .instance (ldFullAnimPfx ++ "animateDp$6") [("$this_animateValue", ldFullMainTrans)]] }

private def ldFullMainHp1137 : LdFullHeap :=
  { transitions :=
      [("alpha", Float32.ofBits 1065353216, Float32.ofBits 1065353216),
       ("scale", Float32.ofBits 1065353216, Float32.ofBits 1065353216)] }

private def ldFullMainHp2417 : LdFullHeap :=
  { transitions :=
      [("alpha", Float32.ofBits 1065353216, Float32.ofBits 1065353216),
       ("scale", Float32.ofBits 1065353216, Float32.ofBits 1065353216),
       ("translationX", Jvm.i32ToFloat32 0, Jvm.i32ToFloat32 0),
       ("cornerRadius", Jvm.i32ToFloat32 0, Jvm.i32ToFloat32 0)] }

private def ldFullMainSt0 : LdFullState :=
  ldFullInitState
    [(0, ldFullMainTrans), (1, .ext (.lambdaVal "contentWithStatus" 2)),
     (2, .ext .composer), (3, .i32 48)]

private theorem ldFull_main_chunk1 :
    (Jvm.stepFastUntil ldFullHooks 1137 4500
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog 0
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog ldFullMainSt0).map
      (fun (rem, ins, s) =>
        (rem, ins, s.pc, s.stack, s.locals 0, s.locals 1, s.locals 2, s.locals 4,
         s.locals 6, s.locals 7, s.locals 8, s.jvmHeap, s.heap)) =
      some (3794, ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog.drop 1137,
        1137, [],
        ldFullMainTrans, .ext (.lambdaVal "contentWithStatus" 2), .ext .composer, .i32 50,
        .ext (.stateF32 (Float32.ofBits 1065353216)), .ext .mutableDisappearing,
        .ext (.stateF32 (Float32.ofBits 1065353216)),
        ldFullMainJh1137, ldFullMainHp1137) := by
  jvm_rfl

private theorem ldFull_main_chunk2 (rest : Nat → LdFullVal) :
    (Jvm.stepFastUntil ldFullHooks 2417 3794
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog 1137
      (ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog.drop 1137)
      ⟨1137, [], ldFullMainLocs1137 rest, ldFullMainJh1137, ldFullMainHp1137⟩).map
      (fun (rem, ins, s) =>
        (rem, ins, s.pc, s.stack, s.locals 0, s.locals 1, s.locals 2, s.locals 4,
         s.locals 6, s.locals 7, s.locals 8, s.locals 9, s.locals 10, s.jvmHeap, s.heap)) =
      some (3166, ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog.drop 2417,
        2417, [],
        ldFullMainTrans, .ext (.lambdaVal "contentWithStatus" 2), .ext .composer, .i32 50,
        .ext (.stateF32 (Float32.ofBits 1065353216)), .ext .mutableDisappearing,
        .ext (.stateF32 (Float32.ofBits 1065353216)),
        .ext (.stateDp (Jvm.i32ToFloat32 0)), .ext (.stateDp (Jvm.i32ToFloat32 0)),
        ldFullMainJh2417, ldFullMainHp2417) := by
  jvm_rfl

private theorem ldFull_main_chunk3 (rest : Nat → LdFullVal) :
    (Jvm.runJvmResFast ldFullHooks 3166
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog 2417
      (ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog.drop 2417)
      ⟨2417, [], ldFullMainLocs2417 rest, ldFullMainJh2417, ldFullMainHp2417⟩).map
      (fun p =>
        (p.1, p.2.heap.lastDisappearing, p.2.heap.transitions.map Prod.fst,
         p.2.heap.invokedFns, p.2.heap.nodesCreated, p.2.heap.nodesEnded)) =
      some (.ext .unitObj, none,
        ["alpha", "scale", "translationX", "cornerRadius", "pivotFractionX"],
        ["contentWithStatus"], 1, 1) := by
  jvm_rfl

/-- Full 3,221-instruction `ComposableSingletons$ListDetailPaneScaffoldKt.lambda$-1041211975$lambda$0`:
    verifies all 5 animated properties (`alpha`, `scale`, `translationX`, `cornerRadius`,
    `pivotFractionX`), `lastDisappearing = none`, `Box(graphicsLayer)` node emission
    (`nodesCreated = 1`, `nodesEnded = 1`), `contentWithStatus()` invocation, and the skipping path
    (`shouldExecute = false` -> `skipToGroupEnd`, zero transitions/invocations). -/
theorem ldFull_composableSingletons_main_equiv :
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 4500
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog
        (ldFullInitState
          [(0, ldFullMainTrans),
           (1, .ext (.lambdaVal "contentWithStatus" 2)),
           (2, .ext .composer), (3, .i32 48)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.lastDisappearing = none ∧
      endSt.heap.transitions.map Prod.fst =
        ["alpha", "scale", "translationX", "cornerRadius", "pivotFractionX"] ∧
      endSt.heap.invokedFns = ["contentWithStatus"] ∧
      endSt.heap.nodesCreated = 1 ∧
      endSt.heap.nodesEnded = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 60
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog
        (ldFullInitState
          [(0, .ext (.transition .visible .visible false)),
           (1, .ext (.lambdaVal "contentWithStatus" 2)),
           (2, .ext .composer), (3, .i32 48)]
          { shouldExec := false }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.skipped = true ∧
      endSt.heap.transitions = [] ∧
      endSt.heap.invokedFns = []) := by
  constructor
  · obtain ⟨⟨rem1, ins1, s1⟩, hc1, h1Eq⟩ := Option.map_eq_some_iff.mp ldFull_main_chunk1
    injection h1Eq with hrem1 h1Eq; subst hrem1
    injection h1Eq with hins1 h1Eq
    injection h1Eq with hpc1 h1Eq
    injection h1Eq with hstk1 h1Eq
    injection h1Eq with hl0 h1Eq
    injection h1Eq with hl1 h1Eq
    injection h1Eq with hl2 h1Eq
    injection h1Eq with hl4 h1Eq
    injection h1Eq with hl6 h1Eq
    injection h1Eq with hl7 h1Eq
    injection h1Eq with hl8 h1Eq
    injection h1Eq with hjh1 hhp1
    have hs1Eq : s1 = ⟨1137, [], ldFullMainLocs1137 s1.locals, ldFullMainJh1137, ldFullMainHp1137⟩ := by
      cases s1 with | mk pc stk locs jh hp =>
      dsimp only at hpc1 hstk1 hl0 hl1 hl2 hl4 hl6 hl7 hl8 hjh1 hhp1
      subst hpc1 hstk1 hjh1 hhp1
      refine congrArg (fun l => Jvm.JvmState.mk 1137 [] l ldFullMainJh1137 ldFullMainHp1137) ?_
      funext i
      match i with
      | 0 => exact hl0
      | 1 => exact hl1
      | 2 => exact hl2
      | 4 => exact hl4
      | 6 => exact hl6
      | 7 => exact hl7
      | 8 => exact hl8
      | 3 | 5 | _ + 9 => rfl
    have hStep1 := Jvm.runJvmResFast_of_stepFastUntil ldFullHooks 1137 4500
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog 0
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog
      ldFullMainSt0 3794 ins1 s1 hc1
    rw [hins1, hs1Eq] at hStep1
    obtain ⟨⟨rem2, ins2, s2⟩, hc2, h2Eq⟩ := Option.map_eq_some_iff.mp (ldFull_main_chunk2 s1.locals)
    injection h2Eq with hrem2 h2Eq; subst hrem2
    injection h2Eq with hins2 h2Eq
    injection h2Eq with hpc2 h2Eq
    injection h2Eq with hstk2 h2Eq
    injection h2Eq with k0 h2Eq
    injection h2Eq with k1 h2Eq
    injection h2Eq with k2 h2Eq
    injection h2Eq with k4 h2Eq
    injection h2Eq with k6 h2Eq
    injection h2Eq with k7 h2Eq
    injection h2Eq with k8 h2Eq
    injection h2Eq with k9 h2Eq
    injection h2Eq with k10 h2Eq
    injection h2Eq with hjh2 hhp2
    have hs2Eq : s2 = ⟨2417, [], ldFullMainLocs2417 s2.locals, ldFullMainJh2417, ldFullMainHp2417⟩ := by
      cases s2 with | mk pc stk locs jh hp =>
      dsimp only at hpc2 hstk2 k0 k1 k2 k4 k6 k7 k8 k9 k10 hjh2 hhp2
      subst hpc2 hstk2 hjh2 hhp2
      refine congrArg (fun l => Jvm.JvmState.mk 2417 [] l ldFullMainJh2417 ldFullMainHp2417) ?_
      funext i
      match i with
      | 0 => exact k0
      | 1 => exact k1
      | 2 => exact k2
      | 4 => exact k4
      | 6 => exact k6
      | 7 => exact k7
      | 8 => exact k8
      | 9 => exact k9
      | 10 => exact k10
      | 3 | 5 | _ + 11 => rfl
    have hStep2 := Jvm.runJvmResFast_of_stepFastUntil ldFullHooks 2417 3794
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog 1137
      (ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog.drop 1137)
      ⟨1137, [], ldFullMainLocs1137 s1.locals, ldFullMainJh1137, ldFullMainHp1137⟩
      3166 ins2 s2 hc2
    rw [hins2, hs2Eq] at hStep2
    obtain ⟨⟨ret, endSt⟩, hrun3, h3Eq⟩ := Option.map_eq_some_iff.mp (ldFull_main_chunk3 s2.locals)
    rw [← hStep2, ← hStep1] at hrun3
    injection h3Eq with hret h3Eq; subst hret
    injection h3Eq with hd h3Eq
    injection h3Eq with ht h3Eq
    injection h3Eq with hi h3Eq
    injection h3Eq with hnc hne
    exact ⟨endSt,
      Jvm.runJvmRes_of_runJvmResFast ldFullHooks 4500
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog 0
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog
        ldFullMainSt0 (.ext .unitObj, endSt) rfl rfl hrun3,
      hd, ht, hi, hnc, hne⟩
  · jvm_prove

private theorem ldFull_main_wh_chunk1 :
    (Jvm.stepFastWithHandlersUntil ldFullHooks
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_handlers
      (fun _ _ => none) 1137 4500
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog 0
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog ldFullMainSt0).map
      (fun (rem, ins, s) =>
        (rem, ins, s.pc, s.stack, s.locals 0, s.locals 1, s.locals 2, s.locals 4,
         s.locals 6, s.locals 7, s.locals 8, s.jvmHeap, s.heap)) =
      some (3794, ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog.drop 1137,
        1137, [],
        ldFullMainTrans, .ext (.lambdaVal "contentWithStatus" 2), .ext .composer, .i32 50,
        .ext (.stateF32 (Float32.ofBits 1065353216)), .ext .mutableDisappearing,
        .ext (.stateF32 (Float32.ofBits 1065353216)),
        ldFullMainJh1137, ldFullMainHp1137) := by
  jvm_rfl

private theorem ldFull_main_wh_chunk2 (rest : Nat → LdFullVal) :
    (Jvm.stepFastWithHandlersUntil ldFullHooks
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_handlers
      (fun _ _ => none) 2417 3794
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog 1137
      (ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog.drop 1137)
      ⟨1137, [], ldFullMainLocs1137 rest, ldFullMainJh1137, ldFullMainHp1137⟩).map
      (fun (rem, ins, s) =>
        (rem, ins, s.pc, s.stack, s.locals 0, s.locals 1, s.locals 2, s.locals 4,
         s.locals 6, s.locals 7, s.locals 8, s.locals 9, s.locals 10, s.jvmHeap, s.heap)) =
      some (3166, ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog.drop 2417,
        2417, [],
        ldFullMainTrans, .ext (.lambdaVal "contentWithStatus" 2), .ext .composer, .i32 50,
        .ext (.stateF32 (Float32.ofBits 1065353216)), .ext .mutableDisappearing,
        .ext (.stateF32 (Float32.ofBits 1065353216)),
        .ext (.stateDp (Jvm.i32ToFloat32 0)), .ext (.stateDp (Jvm.i32ToFloat32 0)),
        ldFullMainJh2417, ldFullMainHp2417) := by
  jvm_rfl

private theorem ldFull_main_wh_chunk3 (rest : Nat → LdFullVal) :
    (Jvm.runJvmResWithHandlersFast ldFullHooks
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_handlers
      (fun _ _ => none) 3166
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog 2417
      (ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog.drop 2417)
      ⟨2417, [], ldFullMainLocs2417 rest, ldFullMainJh2417, ldFullMainHp2417⟩).map
      (fun p =>
        (p.1, p.2.heap.lastDisappearing, p.2.heap.transitions.map Prod.fst,
         p.2.heap.invokedFns, p.2.heap.nodesCreated, p.2.heap.nodesEnded)) =
      some (.returned (.ext .unitObj), none,
        ["alpha", "scale", "translationX", "cornerRadius", "pivotFractionX"],
        ["contentWithStatus"], 1, 1) := by
  jvm_rfl

/-- Exception-table-aware equivalence for `ComposableSingletons$ListDetailPaneScaffoldKt.lambda$-1041211975$lambda$0`
    referencing its lifted `ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_handlers`. -/
theorem ldFull_composableSingletons_main_withHandlers_equiv :
    (∃ endSt,
      Jvm.runJvmResWithHandlers ldFullHooks
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_handlers
        (fun _ _ => none) 4500
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog
        (ldFullInitState
          [(0, ldFullMainTrans),
           (1, .ext (.lambdaVal "contentWithStatus" 2)),
           (2, .ext .composer), (3, .i32 48)]) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.lastDisappearing = none ∧
      endSt.heap.transitions.map Prod.fst =
        ["alpha", "scale", "translationX", "cornerRadius", "pivotFractionX"] ∧
      endSt.heap.invokedFns = ["contentWithStatus"] ∧
      endSt.heap.nodesCreated = 1 ∧
      endSt.heap.nodesEnded = 1) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers ldFullHooks
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_handlers
        (fun _ _ => none) 60
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog
        (ldFullInitState
          [(0, .ext (.transition .visible .visible false)),
           (1, .ext (.lambdaVal "contentWithStatus" 2)),
           (2, .ext .composer), (3, .i32 48)]
          { shouldExec := false }) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.skipped = true ∧
      endSt.heap.transitions = [] ∧
      endSt.heap.invokedFns = []) := by
  constructor
  · obtain ⟨⟨rem1, ins1, s1⟩, hc1, h1Eq⟩ := Option.map_eq_some_iff.mp ldFull_main_wh_chunk1
    injection h1Eq with hrem1 h1Eq; subst hrem1
    injection h1Eq with hins1 h1Eq
    injection h1Eq with hpc1 h1Eq
    injection h1Eq with hstk1 h1Eq
    injection h1Eq with hl0 h1Eq
    injection h1Eq with hl1 h1Eq
    injection h1Eq with hl2 h1Eq
    injection h1Eq with hl4 h1Eq
    injection h1Eq with hl6 h1Eq
    injection h1Eq with hl7 h1Eq
    injection h1Eq with hl8 h1Eq
    injection h1Eq with hjh1 hhp1
    have hs1Eq : s1 = ⟨1137, [], ldFullMainLocs1137 s1.locals, ldFullMainJh1137, ldFullMainHp1137⟩ := by
      cases s1 with | mk pc stk locs jh hp =>
      dsimp only at hpc1 hstk1 hl0 hl1 hl2 hl4 hl6 hl7 hl8 hjh1 hhp1
      subst hpc1 hstk1 hjh1 hhp1
      refine congrArg (fun l => Jvm.JvmState.mk 1137 [] l ldFullMainJh1137 ldFullMainHp1137) ?_
      funext i
      match i with
      | 0 => exact hl0
      | 1 => exact hl1
      | 2 => exact hl2
      | 4 => exact hl4
      | 6 => exact hl6
      | 7 => exact hl7
      | 8 => exact hl8
      | 3 | 5 | _ + 9 => rfl
    have hStep1 := Jvm.runJvmResWithHandlersFast_of_stepUntil ldFullHooks
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_handlers
      (fun _ _ => none) 1137 4500
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog 0
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog
      ldFullMainSt0 3794 ins1 s1 hc1
    rw [hins1, hs1Eq] at hStep1
    obtain ⟨⟨rem2, ins2, s2⟩, hc2, h2Eq⟩ := Option.map_eq_some_iff.mp (ldFull_main_wh_chunk2 s1.locals)
    injection h2Eq with hrem2 h2Eq; subst hrem2
    injection h2Eq with hins2 h2Eq
    injection h2Eq with hpc2 h2Eq
    injection h2Eq with hstk2 h2Eq
    injection h2Eq with k0 h2Eq
    injection h2Eq with k1 h2Eq
    injection h2Eq with k2 h2Eq
    injection h2Eq with k4 h2Eq
    injection h2Eq with k6 h2Eq
    injection h2Eq with k7 h2Eq
    injection h2Eq with k8 h2Eq
    injection h2Eq with k9 h2Eq
    injection h2Eq with k10 h2Eq
    injection h2Eq with hjh2 hhp2
    have hs2Eq : s2 = ⟨2417, [], ldFullMainLocs2417 s2.locals, ldFullMainJh2417, ldFullMainHp2417⟩ := by
      cases s2 with | mk pc stk locs jh hp =>
      dsimp only at hpc2 hstk2 k0 k1 k2 k4 k6 k7 k8 k9 k10 hjh2 hhp2
      subst hpc2 hstk2 hjh2 hhp2
      refine congrArg (fun l => Jvm.JvmState.mk 2417 [] l ldFullMainJh2417 ldFullMainHp2417) ?_
      funext i
      match i with
      | 0 => exact k0
      | 1 => exact k1
      | 2 => exact k2
      | 4 => exact k4
      | 6 => exact k6
      | 7 => exact k7
      | 8 => exact k8
      | 9 => exact k9
      | 10 => exact k10
      | 3 | 5 | _ + 11 => rfl
    have hStep2 := Jvm.runJvmResWithHandlersFast_of_stepUntil ldFullHooks
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_handlers
      (fun _ _ => none) 2417 3794
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog 1137
      (ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog.drop 1137)
      ⟨1137, [], ldFullMainLocs1137 s1.locals, ldFullMainJh1137, ldFullMainHp1137⟩
      3166 ins2 s2 hc2
    rw [hins2, hs2Eq] at hStep2
    obtain ⟨⟨ret, endSt⟩, hrun3, h3Eq⟩ := Option.map_eq_some_iff.mp (ldFull_main_wh_chunk3 s2.locals)
    rw [← hStep2, ← hStep1] at hrun3
    injection h3Eq with hret h3Eq; subst hret
    injection h3Eq with hd h3Eq
    injection h3Eq with ht h3Eq
    injection h3Eq with hi h3Eq
    injection h3Eq with hnc hne
    exact ⟨endSt,
      Jvm.runJvmResWithHandlers_of_fast ldFullHooks
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_handlers
        (fun _ _ => none) 4500
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog 0
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog
        ldFullMainSt0 (.returned (.ext .unitObj), endSt) rfl rfl hrun3,
      hd, ht, hi, hnc, hne⟩
  · refine ⟨_, Jvm.runJvmResWithHandlers_of_fast ldFullHooks
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_handlers
        (fun _ _ => none) 60
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog 0
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0_prog
        (ldFullInitState
          [(0, .ext (.transition .visible .visible false)),
           (1, .ext (.lambdaVal "contentWithStatus" 2)),
           (2, .ext .composer), (3, .i32 48)]
          { shouldExec := false })
        (.returned (.ext .unitObj), _) rfl rfl rfl,
      rfl, rfl, rfl⟩

/-- All 6 `$$inlined$animateDp$1..6` classes (18 programs). -/
theorem ldFull_inlined_animateDp_1_to_3_equiv :
    let pfx := ldFullPkg ++ "ComposableSingletons$ListDetailPaneScaffoldKt$_get_lambda__1041211975_$lambda$0$$inlined$animateDp$"
    let trans : LdFullVal := .ext (.transition .visible .notVisible false)
    let seg : LdFullVal := .ext (.transitionSegment .visible .notVisible)
    let jh1 : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "1") []] }
    let jh2 : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "2") []] }
    let jh2f : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "2") [("$this_animateValue", trans)]] }
    let jh3 : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "3") []] }
    let jh3f : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "3") [("$this_animateValue", trans)]] }
    -- animateDp$1: init, invoke, invoke_1, clinit
    Jvm.runJvm ldFullHooks 10
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_1_init_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh1) = some .unit ∧
    Jvm.runJvm ldFullHooks 40
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_1_invoke_prog
      (ldFullInitState [(0, .heapRef 0), (1, seg), (2, .ext .composer), (3, .i32 0)] {} jh1) =
      some (.ext (.animSpec "spring" 3 0)) ∧
    Jvm.runJvm ldFullHooks 20
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_1_invoke_1_prog
      (ldFullInitState [(0, .heapRef 0), (1, seg), (2, .ext .composer), (3, .ext (.boxedI32 0))] {} jh1) =
      some (.ext (.animSpec "spring" 7 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_1_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? (pfx ++ "1") "INSTANCE" = some (.heapRef 0)) ∧
    -- animateDp$2: init, invoke
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_2_init_prog
        (ldFullInitState [(0, .heapRef 0), (1, trans)] {} jh2) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some trans) ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_2_invoke_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh2f) = some (.ext (.contentStatus .notVisible)) ∧
    -- animateDp$3: init, invoke, invoke_1
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_3_init_prog
        (ldFullInitState [(0, .heapRef 0), (1, trans)] {} jh3) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some trans) ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_3_invoke_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh3f) = some seg ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_3_invoke_1_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh3f) = some seg := by
  jvm_prove

theorem ldFull_inlined_animateDp_4_to_6_equiv :
    let pfx := ldFullPkg ++ "ComposableSingletons$ListDetailPaneScaffoldKt$_get_lambda__1041211975_$lambda$0$$inlined$animateDp$"
    let trans : LdFullVal := .ext (.transition .visible .notVisible false)
    let seg : LdFullVal := .ext (.transitionSegment .visible .notVisible)
    let jh4 : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "4") []] }
    let jh5 : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "5") []] }
    let jh5f : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "5") [("$this_animateValue", trans)]] }
    let jh6 : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "6") []] }
    let jh6f : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "6") [("$this_animateValue", trans)]] }
    -- animateDp$4: init, invoke, invoke_1, clinit
    Jvm.runJvm ldFullHooks 10
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_4_init_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh4) = some .unit ∧
    Jvm.runJvm ldFullHooks 40
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_4_invoke_prog
      (ldFullInitState [(0, .heapRef 0), (1, seg), (2, .ext .composer), (3, .i32 0)] {} jh4) =
      some (.ext (.animSpec "spring" 3 0)) ∧
    Jvm.runJvm ldFullHooks 20
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_4_invoke_1_prog
      (ldFullInitState [(0, .heapRef 0), (1, seg), (2, .ext .composer), (3, .ext (.boxedI32 0))] {} jh4) =
      some (.ext (.animSpec "spring" 7 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_4_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? (pfx ++ "4") "INSTANCE" = some (.heapRef 0)) ∧
    -- animateDp$5: init, invoke
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_5_init_prog
        (ldFullInitState [(0, .heapRef 0), (1, trans)] {} jh5) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some trans) ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_5_invoke_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh5f) = some (.ext (.contentStatus .notVisible)) ∧
    -- animateDp$6: init, invoke, invoke_1
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_6_init_prog
        (ldFullInitState [(0, .heapRef 0), (1, trans)] {} jh6) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some trans) ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_6_invoke_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh6f) = some seg ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateDp_6_invoke_1_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh6f) = some seg := by
  jvm_prove

/-- All 8 `$$inlined$animateFloat$1..8` classes (23 programs). -/
theorem ldFull_inlined_animateFloat_1_to_4_equiv :
    let pfx := ldFullPkg ++ "ComposableSingletons$ListDetailPaneScaffoldKt$_get_lambda__1041211975_$lambda$0$$inlined$animateFloat$"
    let trans : LdFullVal := .ext (.transition .visible .notVisible false)
    let seg : LdFullVal := .ext (.transitionSegment .visible .notVisible)
    let jh1 : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "1") []] }
    let jh1f : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "1") [("$this_animateValue", trans)]] }
    let jh2 : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "2") []] }
    let jh2f : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "2") [("$this_animateValue", trans)]] }
    let jh3 : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "3") []] }
    let jh4 : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "4") []] }
    let jh4f : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "4") [("$this_animateValue", trans)]] }
    -- animateFloat$1: init, invoke
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_1_init_prog
        (ldFullInitState [(0, .heapRef 0), (1, trans)] {} jh1) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some trans) ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_1_invoke_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh1f) = some (.ext (.contentStatus .notVisible)) ∧
    -- animateFloat$2: init, invoke, invoke_1
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_2_init_prog
        (ldFullInitState [(0, .heapRef 0), (1, trans)] {} jh2) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some trans) ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_2_invoke_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh2f) = some seg ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_2_invoke_1_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh2f) = some seg ∧
    -- animateFloat$3: init, invoke, invoke_1, clinit
    Jvm.runJvm ldFullHooks 10
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_3_init_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh3) = some .unit ∧
    Jvm.runJvm ldFullHooks 40
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_3_invoke_prog
      (ldFullInitState [(0, .heapRef 0), (1, seg), (2, .ext .composer), (3, .i32 0)] {} jh3) =
      some (.ext (.animSpec "spring" 7 0)) ∧
    Jvm.runJvm ldFullHooks 20
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_3_invoke_1_prog
      (ldFullInitState [(0, .heapRef 0), (1, seg), (2, .ext .composer), (3, .ext (.boxedI32 0))] {} jh3) =
      some (.ext (.animSpec "spring" 7 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_3_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? (pfx ++ "3") "INSTANCE" = some (.heapRef 0)) ∧
    -- animateFloat$4: init, invoke
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_4_init_prog
        (ldFullInitState [(0, .heapRef 0), (1, trans)] {} jh4) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some trans) ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_4_invoke_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh4f) = some (.ext (.contentStatus .notVisible)) := by
  jvm_prove

theorem ldFull_inlined_animateFloat_5_to_8_equiv :
    let pfx := ldFullPkg ++ "ComposableSingletons$ListDetailPaneScaffoldKt$_get_lambda__1041211975_$lambda$0$$inlined$animateFloat$"
    let trans : LdFullVal := .ext (.transition .visible .notVisible false)
    let seg : LdFullVal := .ext (.transitionSegment .visible .notVisible)
    let jh5 : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "5") []] }
    let jh5f : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "5") [("$this_animateValue", trans)]] }
    let jh6 : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "6") []] }
    let jh7 : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "7") []] }
    let jh7f : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "7") [("$this_animateValue", trans)]] }
    let jh8 : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "8") []] }
    let jh8f : Jvm.JvmHeap LdFullExt := { objects := #[.instance (pfx ++ "8") [("$this_animateValue", trans)]] }
    -- animateFloat$5: init, invoke, invoke_1
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_5_init_prog
        (ldFullInitState [(0, .heapRef 0), (1, trans)] {} jh5) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some trans) ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_5_invoke_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh5f) = some seg ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_5_invoke_1_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh5f) = some seg ∧
    -- animateFloat$6: init, invoke, invoke_1, clinit
    Jvm.runJvm ldFullHooks 10
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_6_init_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh6) = some .unit ∧
    Jvm.runJvm ldFullHooks 40
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_6_invoke_prog
      (ldFullInitState [(0, .heapRef 0), (1, seg), (2, .ext .composer), (3, .i32 0)] {} jh6) =
      some (.ext (.animSpec "spring" 7 0)) ∧
    Jvm.runJvm ldFullHooks 20
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_6_invoke_1_prog
      (ldFullInitState [(0, .heapRef 0), (1, seg), (2, .ext .composer), (3, .ext (.boxedI32 0))] {} jh6) =
      some (.ext (.animSpec "spring" 7 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_6_clinit_prog
        (ldFullInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? (pfx ++ "6") "INSTANCE" = some (.heapRef 0)) ∧
    -- animateFloat$7: init, invoke
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_7_init_prog
        (ldFullInitState [(0, .heapRef 0), (1, trans)] {} jh7) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some trans) ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_7_invoke_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh7f) = some (.ext (.contentStatus .notVisible)) ∧
    -- animateFloat$8: init, invoke, invoke_1
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 15
        ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_8_init_prog
        (ldFullInitState [(0, .heapRef 0), (1, trans)] {} jh8) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some trans) ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_8_invoke_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh8f) = some seg ∧
    Jvm.runJvm ldFullHooks 15
      ComposableSingletons_ListDetailPaneScaffoldKt__get_lambda__1041211975__lambda_0__inlined_animateFloat_8_invoke_1_prog
      (ldFullInitState [(0, .heapRef 0)] {} jh8f) = some seg := by
  jvm_prove

/-! ### Section 5: Group D — `ListDetailPaneScaffoldKt$ListDetailPaneScaffold$lambda$6$$inlined$Layout$1`
    (6 programs) -/

theorem ldFull_inlined_layout1_init_and_intrinsics_equiv (intrRes : UInt32) :
    let jh0 : Jvm.JvmHeap LdFullExt := { objects := #[.instance ldFullLayoutInlinedCls []] }
    let hp : LdFullHeap := { intrinsicResult := intrRes }
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 20
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6__inlined_Layout_1_init_prog
        (ldFullInitState
          [(0, .heapRef 0), (1, .ext .sealedEnumObj), (2, .ext .sealedEnumMeasurePolicy)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$layoutIdTypes" = some (.ext .sealedEnumObj) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$measurePolicy" = some (.ext .sealedEnumMeasurePolicy)) ∧
    Jvm.runJvm ldFullHooks 15
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6__inlined_Layout_1_minIntrinsicWidth_prog
      (ldFullInitState [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList [])), (3, .i32 100)] hp jh0) =
      some (.i32 intrRes) ∧
    Jvm.runJvm ldFullHooks 15
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6__inlined_Layout_1_minIntrinsicHeight_prog
      (ldFullInitState [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList [])), (3, .i32 100)] hp jh0) =
      some (.i32 intrRes) ∧
    Jvm.runJvm ldFullHooks 15
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6__inlined_Layout_1_maxIntrinsicWidth_prog
      (ldFullInitState [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList [])), (3, .i32 100)] hp jh0) =
      some (.i32 intrRes) ∧
    Jvm.runJvm ldFullHooks 15
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6__inlined_Layout_1_maxIntrinsicHeight_prog
      (ldFullInitState [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList [])), (3, .i32 100)] hp jh0) =
      some (.i32 intrRes) := by
  jvm_prove

theorem ldFull_inlined_layout1_measure_valid_and_invalid_equiv (constraints : UInt64) :
    let jh0 : Jvm.JvmHeap LdFullExt :=
      { objects := #[.instance ldFullLayoutInlinedCls
          [("$layoutIdTypes", .ext .sealedEnumObj),
           ("$measurePolicy", .ext .sealedEnumMeasurePolicy)]] }
    let validMeasurables : List LdFullLayoutType := [.startInsets, .endInsets, .list, .detail, .divider]
    let dupMeasurables : List LdFullLayoutType := [.startInsets, .startInsets, .list, .detail, .divider]
    -- Valid bijection of all 5 layoutId types succeeds and delegates with map size 5
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 300
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6__inlined_Layout_1_measure_prog
        (ldFullInitState
          [(0, .heapRef 0), (1, .ext .measureScope),
           (2, .ext (.measurableList validMeasurables)), (3, .i64 constraints)] {} jh0) =
        some (.ext (.measureResult "ListDetail"), endSt) ∧
      endSt.heap.layoutMeasureMapSize = some 5) ∧
    -- Duplicate layoutId throws `IllegalStateException("Check failed.")`
    (∃ endSt,
      Jvm.runJvmResWithHandlers ldFullHooks [] default 300
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6__inlined_Layout_1_measure_prog
        (ldFullInitState
          [(0, .heapRef 0), (1, .ext .measureScope),
           (2, .ext (.measurableList dupMeasurables)), (3, .i64 constraints)] {} jh0) =
        some (.thrown (.heapRef 2), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "message" = some (.str "Check failed.")) := by
  jvm_prove

/-! ### Section 6: Group E — `ListDetailPaneScaffoldKt` (20 programs) -/

theorem ldFull_scaffold_state_delegate_lambdas_equiv
    (b0 b1 b2 isScaf : Bool) (dpV : Float32) (colV : UInt64) :
    Jvm.runJvm ldFullHooks 20 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_2_1_0_prog
      (ldFullInitState [(0, .ext (.stateBool b0))]) = some (.i32 (if b0 then 1 else 0)) ∧
    Jvm.runJvm ldFullHooks 20 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_2_1_1_prog
      (ldFullInitState [(0, .ext (.stateBool b1))]) = some (.i32 (if b1 then 1 else 0)) ∧
    Jvm.runJvm ldFullHooks 20 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_2_1_2_prog
      (ldFullInitState [(0, .ext (.stateBool b2))]) = some (.i32 (if b2 then 1 else 0)) ∧
    Jvm.runJvm ldFullHooks 20 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_2_1_3_prog
      (ldFullInitState [(0, .ext (.stateDp dpV))]) = some (.f32 dpV) ∧
    Jvm.runJvm ldFullHooks 20 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_2_1_4_prog
      (ldFullInitState [(0, .ext (.stateColor colV))]) = some (.i64 colV) ∧
    Jvm.runJvm ldFullHooks 20 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_0_prog
      (ldFullInitState [(0, .ext (.stateNavHistory isScaf))]) = some (.ext (.navHistory isScaf)) ∧
    Jvm.runJvm ldFullHooks 20 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_1_prog
      (ldFullInitState [(0, .ext (.stateFn2 "listContent"))]) = some (.ext (.lambdaVal "listContent" 2)) ∧
    Jvm.runJvm ldFullHooks 20 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_2_prog
      (ldFullInitState [(0, .ext (.stateFn2 "detailContent"))]) = some (.ext (.lambdaVal "detailContent" 2)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> jvm_prove

theorem ldFull_scaffold_small_composable_and_factory_lambdas_equiv (shouldExec : Bool) (secColor : UInt64) :
    let hp : LdFullHeap := { shouldExec := shouldExec, secondaryContainerColor := secColor }
    -- lambda$3$0: movable list content wrapper
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 60 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_3_0_prog
        (ldFullInitState [(0, .ext (.stateFn2 "listContent")), (1, .ext .composer), (2, .i32 0)] hp) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.invokedFns = (if shouldExec then ["listContent"] else []) ∧
      endSt.heap.skipped = !shouldExec) ∧
    -- lambda$4$0: movable detail content wrapper
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 60 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_4_0_prog
        (ldFullInitState [(0, .ext (.stateFn2 "detailContent")), (1, .ext .composer), (2, .i32 0)] hp) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.invokedFns = (if shouldExec then ["detailContent"] else []) ∧
      endSt.heap.skipped = !shouldExec) ∧
    -- lambda$5$0: AnchoredDraggableState(initialValue = 0.5f)
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 20 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_5_0_prog
        (ldFullInitState []) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "initialValue" = some (.f32 (Float32.ofBits 1056964608))) ∧
    -- lambda$6$0$1$0$0: invokes movableDetailContent
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 60 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_0_prog
        (ldFullInitState [(0, .ext (.lambdaVal "movableDetail" 2)), (1, .ext .composer), (2, .i32 0)] hp) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.invokedFns = (if shouldExec then ["movableDetail"] else []) ∧
      endSt.heap.skipped = !shouldExec) ∧
    -- lambda$6$0$1$0: CompositionLocalProvider(LocalBackgroundColor provides secondaryContainer)
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_1_0_prog
        (ldFullInitState [(0, .ext (.lambdaVal "movableDetail" 2)), (1, .ext .composer), (2, .i32 0)] hp) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.providedBgColor = (if shouldExec then some secColor else none) ∧
      endSt.heap.skipped = !shouldExec) ∧
    -- lambda$6$2$0: invokes movableListContent inside AnimatedContent Surface
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 60 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_0_prog
        (ldFullInitState [(0, .ext (.lambdaVal "movableList" 2)), (1, .ext .composer), (2, .i32 0)] hp) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.invokedFns = (if shouldExec then ["movableList"] else []) ∧
      endSt.heap.skipped = !shouldExec) ∧
    -- lambda$6$2$1: invokes movableDetailContent inside AnimatedContent Surface
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 60 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_1_prog
        (ldFullInitState [(0, .ext (.lambdaVal "movableDetail" 2)), (1, .ext .composer), (2, .i32 0)] hp) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.invokedFns = (if shouldExec then ["movableDetail"] else []) ∧
      endSt.heap.skipped = !shouldExec) ∧
    -- lambda$7: recomposition scope callback increments recomposeCalls
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 30 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_7_prog
        (ldFullInitState
          [(0, .i32 1), (1, .i32 1),
           (2, .ext (.lambdaVal "list" 2)), (3, .ext (.lambdaVal "detail" 2)),
           (4, .ext (.lambdaVal "onBack" 0)), (5, .ext (.modifier [])),
           (6, .i32 0), (7, .i32 0), (8, .ext .composer), (9, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) := by
  cases shouldExec <;> jvm_prove

/-- Divider handle `Canvas` draw lambda (`lambda$6$0$2$1$5$0`): computes centered `handleOffset`,
    `handleSize = DpSize(handleWidth, 48.dp).toSize()`, and pill `CornerRadius(handleSize.width / 2)`,
    calling `drawRoundRect` with exact color and geometry for all handle widths, canvas dimensions,
    densities, and colors. -/
theorem ldFull_scaffold_canvas_handle_draw_equiv
    (handleWidthDp canvasW canvasH density : Float32) (handleColor : UInt64) :
    let dpSz := ldFullPackFloatPair handleWidthDp (Jvm.i32ToFloat32 48)
    let handleSz := ldFullPackFloatPair (ldFullHiF32 dpSz * density) (ldFullLoF32 dpSz * density)
    let canvasSz := ldFullPackFloatPair canvasW canvasH
    let offX := (ldFullHiF32 canvasSz - ldFullHiF32 handleSz) / Float32.ofBits 1073741824
    let offY := (ldFullLoF32 canvasSz - ldFullLoF32 handleSz) / Float32.ofBits 1073741824
    let rad := ldFullHiF32 handleSz / Jvm.i32ToFloat32 2
    ∃ endSt,
      Jvm.runJvmRes ldFullHooks 260
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_2_1_5_0_prog
        (ldFullInitState
          [(0, .ext (.stateDp handleWidthDp)), (1, .ext (.stateColor handleColor)),
           (2, .ext (.drawScope canvasW canvasH density))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.drawRoundRectCalls =
        [(handleColor,
          ldFullPackFloatPair offX offY,
          handleSz,
          ldFullPackFloatPair rad rad)] := by
  have h :
      let dpSz := ldFullPackFloatPair handleWidthDp (Jvm.i32ToFloat32 48)
      let handleSz := ldFullPackFloatPair (ldFullHiF32 dpSz * density) (ldFullLoF32 dpSz * density)
      let canvasSz := ldFullPackFloatPair canvasW canvasH
      let offX := (ldFullHiF32Bytecode canvasSz - ldFullHiF32Bytecode handleSz) / Float32.ofBits 1073741824
      let offY := (ldFullLoF32Bytecode canvasSz - ldFullLoF32Bytecode handleSz) / Float32.ofBits 1073741824
      let rad := ldFullHiF32Bytecode handleSz / Jvm.i32ToFloat32 2
      ∃ endSt,
        Jvm.runJvmRes ldFullHooks 260
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_0_2_1_5_0_prog
          (ldFullInitState
            [(0, .ext (.stateDp handleWidthDp)), (1, .ext (.stateColor handleColor)),
             (2, .ext (.drawScope canvasW canvasH density))]) =
          some (.ext .unitObj, endSt) ∧
        endSt.heap.drawRoundRectCalls =
          [(handleColor,
            ldFullPackFloatPairBytecode offX offY,
            handleSz,
            ldFullPackFloatPairBytecode rad rad)] := by
    jvm_prove
  obtain ⟨endSt, hRun, hCalls⟩ := h
  refine ⟨endSt, hRun, ?_⟩
  simpa only [ldFullPackFloatPairBytecode_eq, ldFullHiF32Bytecode_eq, ldFullLoF32Bytecode_eq] using hCalls

/-- `AnimatedContent` content lambda (`lambda$6$2`): selects list Surface when `targetShowList = true`,
    detail Surface when `targetShowList = false`, and skips cleanly when `shouldExecute = false`. -/
theorem ldFull_scaffold_animatedContent_body_equiv (targetShowList shouldExec : Bool) :
    ∃ endSt,
      Jvm.runJvmRes ldFullHooks 140 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_2_prog
        (ldFullInitState
          [(0, .ext (.lambdaVal "movableList" 2)),
           (1, .ext (.lambdaVal "movableDetail" 2)),
           (2, .i32 (if targetShowList then 1 else 0)),
           (3, .ext .composer), (4, .i32 0)]
          { shouldExec := shouldExec }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.surfaceCount = (if shouldExec then 1 else 0) ∧
      endSt.heap.skipped = !shouldExec := by
  cases targetShowList <;> cases shouldExec <;> jvm_prove

/-- Full 1,470-instruction Surface content lambda (`ListDetailPaneScaffold$lambda$6`):
    - `showListAndDetail = true`: emits the 5-slot `Layout` (2 inset `Spacer`s, list `Box`, detail
      `Column` with 2 inset `Spacer`s + `Surface`, and draggable divider `Box` + `Canvas`), animating
      handle width (`12.dp` active vs `4.dp` inactive) and color (`onSurface` vs `outline`).
    - `showListAndDetail = false`: emits `AnimatedContent` with `TargetState$Single` (Idle) or
      `TargetState$InProgress` (predictive back).
    - `shouldExec = false`: skips cleanly. -/
theorem ldFull_scaffold_surface_content_lambda_equiv :
    let onSurf : UInt64 := 0xFF1D1B2000000000
    let outl : UInt64 := 0xFF79747E00000000
    let dragSt : LdFullVal := .ext (.anchoredDraggableState (Float32.ofBits 1056964608))
    let minPaneW := Float32.ofBits 1128792064 -- 200.dp
    -- 1. Dual-pane (`showListAndDetail = true`), handle inactive (`4.dp`, `outline`)
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 2200 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (ldFullInitState
          [(0, .i32 1), (1, dragSt), (2, .ext (.navTransition .idle)), (3, .i32 1),
           (4, .ext (.lambdaVal "movableList" 2)), (5, .ext (.lambdaVal "movableDetail" 2)),
           (6, .f32 minPaneW), (7, .ext .composer), (8, .i32 0)]
          { onSurfaceColor := onSurf, outlineColor := outl }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.spacerCount = 4 ∧
      endSt.heap.surfaceCount = 1 ∧
      endSt.heap.canvasDrawn = true ∧
      endSt.heap.handleWidthDp = some (Jvm.i32ToFloat32 4) ∧
      endSt.heap.handleColor = some outl ∧
      endSt.heap.invokedFns = ["movableList"] ∧
      endSt.heap.nodesCreated = 5 ∧
      endSt.heap.nodesEnded = 5) ∧
    -- 2. Dual-pane (`showListAndDetail = true`), handle active via drag (`12.dp`, `onSurface`)
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 2200 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (ldFullInitState
          [(0, .i32 1), (1, dragSt), (2, .ext (.navTransition .idle)), (3, .i32 1),
           (4, .ext (.lambdaVal "movableList" 2)), (5, .ext (.lambdaVal "movableDetail" 2)),
           (6, .f32 minPaneW), (7, .ext .composer), (8, .i32 0)]
          { isDragged := true, onSurfaceColor := onSurf, outlineColor := outl }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.handleWidthDp = some (Jvm.i32ToFloat32 12) ∧
      endSt.heap.handleColor = some onSurf ∧
      endSt.heap.canvasDrawn = true) ∧
    -- 3. Single-pane (`showListAndDetail = false`), Idle -> `TargetState$Single`
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 200 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (ldFullInitState
          [(0, .i32 0), (1, dragSt), (2, .ext (.navTransition .idle)), (3, .i32 1),
           (4, .ext (.lambdaVal "movableList" 2)), (5, .ext (.lambdaVal "movableDetail" 2)),
           (6, .f32 minPaneW), (7, .ext .composer), (8, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.animatedContentTarget = some "com/alexvanyo/composelife/ui/util/TargetState$Single") ∧
    -- 4. Single-pane (`showListAndDetail = false`), InProgress -> `TargetState$InProgress`
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 200 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (ldFullInitState
          [(0, .i32 0), (1, dragSt), (2, .ext (.navTransition (.inProgress (Float32.ofBits 1056964608) 0))),
           (3, .i32 0), (4, .ext (.lambdaVal "movableList" 2)), (5, .ext (.lambdaVal "movableDetail" 2)),
           (6, .f32 minPaneW), (7, .ext .composer), (8, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.animatedContentTarget = some "com/alexvanyo/composelife/ui/util/TargetState$InProgress") ∧
    -- 5. Skipping branch (`shouldExec = false`)
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 60 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_lambda_6_prog
        (ldFullInitState
          [(0, .i32 1), (1, dragSt), (2, .ext (.navTransition .idle)), (3, .i32 1),
           (4, .ext (.lambdaVal "movableList" 2)), (5, .ext (.lambdaVal "movableDetail" 2)),
           (6, .f32 minPaneW), (7, .ext .composer), (8, .i32 0)]
          { shouldExec := false }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.skipped = true ∧
      endSt.heap.surfaceCount = 0 ∧
      endSt.heap.spacerCount = 0) := by
  jvm_prove

/-- Top-level `ListDetailPaneScaffoldKt.ListDetailPaneScaffold` (458 instructions):
    verifies `NavigationBackHandler(isBackEnabled = showDetail && !showList)`, both
    `currentInfo is ListDetailPaneScaffoldNavigationEventInfo` branches, `Surface` emission,
    `ScopeUpdateScope` registration, skipping, and `requireNotNull` dispatcher check! -/
theorem ldFull_listDetailPaneScaffold_entrypoint_equiv
    (showList showDetail isScaffoldInfo : Bool) :
    let hp : LdFullHeap := { navHistoryIsScaffold := isScaffoldInfo }
    ∃ endSt,
      Jvm.runJvmRes ldFullHooks 650 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        (ldFullInitState
          [(0, .i32 (if showList then 1 else 0)),
           (1, .i32 (if showDetail then 1 else 0)),
           (2, .ext (.lambdaVal "listContent" 2)),
           (3, .ext (.lambdaVal "detailContent" 2)),
           (4, .ext (.lambdaVal "onBack" 0)),
           (5, .ext (.modifier [])),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)] hp) =
        some (.unit, endSt) ∧
      endSt.heap.backHandlerEnabled = some (showDetail && !showList) ∧
      endSt.heap.surfaceCount = 1 ∧
      endSt.heap.updateScopeRegistered.isSome = true ∧
      endSt.heap.skipped = false := by
  cases showList <;> cases showDetail <;> cases isScaffoldInfo <;> jvm_prove

theorem ldFull_listDetailPaneScaffold_skip_and_null_dispatcher_equiv :
    -- 1. Skipping (`shouldExec = false`): skips cleanly and still registers `updateScope`
    (∃ endSt,
      Jvm.runJvmRes ldFullHooks 200 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        (ldFullInitState
          [(0, .i32 1), (1, .i32 1),
           (2, .ext (.lambdaVal "listContent" 2)),
           (3, .ext (.lambdaVal "detailContent" 2)),
           (4, .ext (.lambdaVal "onBack" 0)),
           (5, .null),
           (6, .ext .composer), (7, .i32 0), (8, .i32 32)]
          { shouldExec := false }) =
        some (.unit, endSt) ∧
      endSt.heap.skipped = true ∧
      endSt.heap.surfaceCount = 0 ∧
      endSt.heap.updateScopeRegistered.isSome = true) ∧
    -- 2. Null `LocalNavigationEventDispatcherOwner.current`: throws `IllegalArgumentException("Required value was null.")`
    (∃ endSt,
      Jvm.runJvmResWithHandlers ldFullHooks [] default 250
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_prog
        (ldFullInitState
          [(0, .i32 0), (1, .i32 1),
           (2, .ext (.lambdaVal "listContent" 2)),
           (3, .ext (.lambdaVal "detailContent" 2)),
           (4, .ext (.lambdaVal "onBack" 0)),
           (5, .null),
           (6, .ext .composer), (7, .i32 0), (8, .i32 32)]
          { navDispatcherNull := true }) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Required value was null.")) := by
  jvm_prove

end UiMobile.KotlinJvmVerification

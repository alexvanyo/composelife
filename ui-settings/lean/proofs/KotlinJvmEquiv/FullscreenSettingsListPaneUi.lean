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
set_option maxHeartbeats 600000

/-- Pure specification of the 4 `SettingsCategory` variants in declaration order. -/
inductive FslpCategory where
  | algorithm
  | visual
  | patternCollections
  | featureFlags
  deriving DecidableEq, Repr, Inhabited

def FslpCategory.all : List FslpCategory :=
  [.algorithm, .visual, .patternCollections, .featureFlags]

def FslpCategory.title : FslpCategory → String
  | .algorithm => "Algorithm"
  | .visual => "Visual"
  | .patternCollections => "PatternCollections"
  | .featureFlags => "FeatureFlags"

def FslpCategory.filledIcon : FslpCategory → String
  | .algorithm => "Filled.Analytics"
  | .visual => "Filled.Palette"
  | .patternCollections => "Filled.Dataset"
  | .featureFlags => "Filled.Flag"

def FslpCategory.outlinedIcon : FslpCategory → String
  | .algorithm => "Outlined.Analytics"
  | .visual => "Outlined.Palette"
  | .patternCollections => "Outlined.Dataset"
  | .featureFlags => "Outlined.Flag"

/-- Canonical Material3 surface / surfaceVariant color tokens for `SettingsCategoryButton`. -/
def fslpSurfaceColor : UInt64 := 0xFFFEF7FF00000000
def fslpSurfaceVariantColor : UInt64 := 0xFFE7E0EC00000000

/-- Compact 8-constructor domain extension for `FullscreenSettingsListPaneKt` and
    `ComposableSingletons$FullscreenSettingsListPaneKt`:
    - `tok`: 0=Strings, 1=ComposableSingletons, 2=SettingsCategory.Companion,
             3=WindowInsetsSides.Companion, 4=CardDefaults, 5=Typography, 6=SemanticsPropertyReceiver
    - `tagged`: 0=ParameterizedString, 1=PaddingValues, 2=TextStyle
    - `objId`: 0=FullscreenSettingsListPaneState, 1=ScrollState, 2=CategoryIterator -/
inductive FslpUserExt where
  | tok (tag : UInt8)
  | tagged (tag : UInt8) (val : String)
  | objId (tag : UInt8) (id : Nat)
  | cat (c : FslpCategory)
  | catList (cats : List FslpCategory)
  | dpVal (isBoxed : Bool) (dp : Float32)
  | shape (dpBits : UInt32)
  | cardColors (containerColor : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Snapshot-backed state for a `FullscreenSettingsListPaneState` object ID. -/
structure FslpListPaneStateData where
  settingsCategory : FslpCategory := .algorithm
  isListVisible : Bool := true
  isDetailVisible : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap for `FullscreenSettingsListPaneKt` verification. -/
structure FslpUserHeap where
  listPaneStates : List (Nat × FslpListPaneStateData) := []
  scrollCanBackward : List (Nat × Bool) := []
  iters : List (Nat × List FslpCategory) := []
  nextIterId : Nat := 0
  selectedSem : Option Bool := none
  lastCallback : Option String := none
  lastSelectedCat : Option FslpCategory := none
  deriving DecidableEq, Repr, Inhabited

abbrev FslpExt := ComposeExt FslpUserExt
abbrev FslpHeap := ComposeHeap FslpUserExt FslpUserHeap
abbrev FslpVal := Jvm.JvmVal FslpExt

private def fslpLookupPaneState? (hp : FslpUserHeap) (id : Nat) : Option FslpListPaneStateData :=
  (hp.listPaneStates.find? (fun p => p.1 == id)).map Prod.snd

private def fslpLookupScrollCanBackward? (hp : FslpUserHeap) (id : Nat) : Option Bool :=
  (hp.scrollCanBackward.find? (fun p => p.1 == id)).map Prod.snd

private def fslpLookupIter? (hp : FslpUserHeap) (id : Nat) : Option (List FslpCategory) :=
  (hp.iters.find? (fun p => p.1 == id)).map Prod.snd

private def fslpUpdateIter (iters : List (Nat × List FslpCategory)) (id : Nat)
    (rest : List FslpCategory) : List (Nat × List FslpCategory) :=
  iters.map fun p => if p.1 == id then (id, rest) else p

def fslpSingNeg509Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt._get_lambda__509788279_$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def fslpSing1457Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt._get_lambda_1457476407_$lambda$0:(Landroidx/compose/material3/TooltipScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def fslpSing1950Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt._get_lambda_1950515645_$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def fslpListLam0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt.SettingsCategoryList$lambda$0:(Landroidx/compose/foundation/ScrollState;ZLkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def fslpListLam01Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt.SettingsCategoryList$lambda$0$1:(ZLkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def fslpListLam01000Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt.SettingsCategoryList$lambda$0$1$0$0$0:(Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def fslpListLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt.SettingsCategoryList$lambda$1:(Landroidx/compose/foundation/ScrollState;ZLcom/alexvanyo/composelife/ui/settings/SettingsCategory;Lkotlin/jvm/functions/Function1;Landroidx/compose/foundation/layout/PaddingValues;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def fslpListLam10000Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt.SettingsCategoryList$lambda$1$0$0$0$0:(Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;)Lkotlin/Unit;"

def fslpBtnLam00Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt.SettingsCategoryButton$lambda$0$0:(ZZLandroidx/compose/ui/semantics/SemanticsPropertyReceiver;)Lkotlin/Unit;"

def fslpBtnLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt.SettingsCategoryButton$lambda$1:(Landroidx/compose/ui/graphics/vector/ImageVector;Ljava/lang/String;Landroidx/compose/foundation/layout/ColumnScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Active composer heap for standalone composable lambda execution inside a parent group. -/
def fslpLambdaInitHeap (user : FslpUserHeap := {}) : FslpHeap :=
  { composer := Compose.startRestartGroup {} 0,
    lambdas := [(0, (fslpSingNeg509Sig, []))],
    nextLambdaId := 1,
    user := user }

private def fslpUserEqualsModeled : FslpUserExt → Bool
  | .objId 2 _ => false
  | _ => true

private def fslpUserRefEq? : FslpUserExt → FslpUserExt → Option Bool
  | .tok t1, .tok t2 =>
    if t1 == t2 then (if t1 < 5 then some true else none) else some false
  | .objId t1 i1, .objId t2 i2 =>
    if t1 == t2 then (if t1 < 2 then some (i1 == i2) else none) else some false
  | .cat c1, .cat c2 => some (c1 == c2)
  | .tagged t1 v1, .tagged t2 v2 =>
    if t1 == t2 then (if t1 == 1 then some (v1 == v2) else none) else some false
  | .catList _, .catList _
  | .dpVal _ _, .dpVal _ _
  | .shape _, .shape _
  | .cardColors _, .cardColors _ => none
  | _, _ => some false

private def fslpExtractLambda (hp : FslpHeap) (lamVal : FslpVal) (expectedArity : Nat) :
    Option (String × List FslpVal) :=
  match lamVal with
  | .ext (.composableLambda _ target capId arity) | .ext (.lambda target capId arity) =>
    if arity != expectedArity then none
    else
      match getLambda? hp capId with
      | some (storedTarget, cs) => if storedTarget == target then some (target, cs) else none
      | none => none
  | _ => none

private def fslpColorTokenName (c : UInt64) : String :=
  if c == fslpSurfaceVariantColor then "surfaceVariant"
  else if c == fslpSurfaceColor then "surface"
  else "other"

private def fslpSidesLabel (sides : UInt32) : String :=
  if sides == 31 then "Horizontal+Top"
  else if sides == 15 then "Horizontal"
  else if sides == 16 then "Top"
  else "Other"

private def fslpDescArity (cls method desc : String) : Option Nat :=
  match method with
  | "<init>" | "endNode" | "endReplaceGroup" | "endRestartGroup" | "getAbove-lOKsHw4" | "getApplier" | "getApplyOnDeactivatedNodeAssertion" | "getCanScrollBackward" | "getCenter" | "getCenterHorizontally" | "getCenterStart" | "getCenterVertically" | "getConstructor" | "getCurrentCompositionLocalMap" | "getEmpty" | "getHorizontal-JoeWqyM" | "getInserting" | "getLambda$-509788279$ComposeLife_ui_settings" | "getLambda$1457476407$ComposeLife_ui_settings" | "getLambda$1950515645$ComposeLife_ui_settings" | "getSetCompositeKeyHash" | "getSetMeasurePolicy" | "getSetModifier" | "getSetResolvedCompositionLocals" | "getSettingsCategory" | "getSurface-0d7_KjU" | "getSurfaceVariant-0d7_KjU" | "getTitleLarge" | "getTitleMedium" | "getTop-JoeWqyM" | "getTopStart" | "getValue" | "hasNext" | "invalidApplier" | "isDetailVisible" | "isListVisible" | "isTraceInProgress" | "iterator" | "next" | "rememberedValue" | "skipToGroupEnd" | "startReusableNode" | "traceEventEnd" | "unbox-impl" | "useNode" => some 0
  | "RoundedCornerShape-0680j_4" | "SettingsCategoryList$lambda$0$0" | "changed" | "changedInstance" | "constructor-impl" | "createNode" | "getArrowBack" | "getBack" | "getSettings" | "get_values" | "hashCode" | "invoke" | "safeDrawingPadding" | "sourceInformationMarkerEnd" | "spacedBy-0680j_4" | "startReplaceGroup" | "startRestartGroup" | "then" | "updateChangedFlags" | "updateRememberedValue" | "updateScope" | "valueOf" => some 1
  | "align" | "areEqual" | "checkNotNullParameter" | "consumeWindowInsets" | "getColorScheme" | "getCurrentCompositeKeyHashCode" | "getTypography" | "height-3ABfNKs" | "materializeModifier" | "maybeCachedBoxMeasurePolicy" | "only-bOOhFvg" | "padding" | "padding-3ABfNKs" | "plus-gK_yJZ4" | "reconcile-impl" | "setSelected" | "shouldExecute" | "sourceInformation" | "windowInsetsPadding" => some 2
  | "composableLambdaInstance" | "getFilledIcon" | "getOutlinedIcon" | "getSafeDrawing" | "getTitle" | "parameterizedStringResource" | "set-impl" | "sourceInformationMarkerStart" => some 3
  | "columnMeasurePolicy" | "fillMaxSize$default" | "fillMaxWidth$default" | "rememberScrollState" | "rowMeasurePolicy" | "traceEventStart" => some 4
  | "padding-VpY3zN4$default" | "rememberComposableLambda" | "rememberTooltipPositionProvider-Hu5FAss" | "semantics$default" => some 5
  | "SettingsCategoryButton" | "rememberTooltipState" | "weight$default" => some 6
  | "FullscreenSettingsListPane" | "Icon-ww6aTOc" | "animateDpAsState-AjpBEmI" | "cardColors-ro_MJ88" | "sizeIn-qDBjuR0$default" | "verticalScroll$default" => some 7
  | "IconButton" | "SettingsCategoryList" => some 10
  | "Surface-T9BRK9s" => some 11
  | "Card" | "TooltipBox" => some 12
  | "PlainTooltip-gv3ox5I" | "Scaffold-TvnljyQ" => some 13
  | "Text-Nvy7gAk" => some 22
  | "LambdaMetafactory" =>
    if cls == "<invokedynamic-packed>" then
      match desc with
      | "()Lkotlin/jvm/functions/Function2;" => some 2
      | "()Lkotlin/jvm/functions/Function3;" => some 3
      | "(Landroidx/compose/foundation/ScrollState;ZLcom/alexvanyo/composelife/ui/settings/SettingsCategory;Lkotlin/jvm/functions/Function1;)Lkotlin/jvm/functions/Function3;" => some 67
      | "(Landroidx/compose/foundation/ScrollState;ZLkotlin/jvm/functions/Function0;)Lkotlin/jvm/functions/Function2;" => some 50
      | "(Landroidx/compose/ui/graphics/vector/ImageVector;Ljava/lang/String;)Lkotlin/jvm/functions/Function3;" => some 35
      | "(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 98
      | "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;ZLandroidx/compose/foundation/ScrollState;Lkotlin/jvm/functions/Function1;ZLkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 146
      | "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;ZZLkotlin/jvm/functions/Function0;I)Lkotlin/jvm/functions/Function2;" => some 82
      | "(Lkotlin/jvm/functions/Function0;)Lkotlin/jvm/functions/Function2;" => some 18
      | "(Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;)Lkotlin/jvm/functions/Function0;" => some 32
      | "(ZLkotlin/jvm/functions/Function0;)Lkotlin/jvm/functions/Function2;" => some 34
      | "(ZZ)Lkotlin/jvm/functions/Function1;" => some 33
      | _ => none
    else none
  | _ => none

/-- Compositional hooks for `FullscreenSettingsListPaneKt` and
    `ComposableSingletons$FullscreenSettingsListPaneKt`. -/
def fslpHooks
    (runChild : String → List FslpVal → List FslpVal → Jvm.JvmHeap FslpExt → FslpHeap →
      Option (List UiNode × Jvm.JvmHeap FslpExt × FslpHeap))
    (onElevationDelegate : FslpVal → Jvm.JvmHeap FslpExt → FslpHeap →
      Option (Option FslpVal × Jvm.JvmHeap FslpExt × FslpHeap) :=
      fun _ _ _ => none)
    (onSettingsCategoryButton : List FslpVal → Jvm.JvmHeap FslpExt → FslpHeap →
      Option (Option FslpVal × Jvm.JvmHeap FslpExt × FslpHeap) :=
      fun args jh hp => some (none, jh, recordRecompose hp args))
    (onSettingsCategoryList : List FslpVal → Jvm.JvmHeap FslpExt → FslpHeap →
      Option (Option FslpVal × Jvm.JvmHeap FslpExt × FslpHeap) :=
      fun args jh hp => some (none, jh, recordRecompose hp args)) :
    Jvm.JvmHooks FslpExt FslpHeap :=
  let h0 : Jvm.JvmHooks FslpExt FslpHeap := mkComposeHooks
    (userEqualsModeled := fslpUserEqualsModeled)
    (userRefEq? := fslpUserRefEq?)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .shape _, "androidx/compose/ui/graphics/Shape" => some (.ext (.user u))
      | .dpVal true _, "androidx/compose/ui/unit/Dp" => some (.ext (.user u))
      | .cat _, "com/alexvanyo/composelife/ui/settings/SettingsCategory" => some (.ext (.user u))
      | .catList _, "java/lang/Iterable" => some (.ext (.user u))
      | _, _ => none)
    (descArity := fslpDescArity)
    (userGetStatic := fun st cls field _ =>
      match st.jvmHeap.getStatic? cls field with
      | some v => some v
      | none =>
        match cls, field with
        | "androidx/compose/foundation/layout/WindowInsetsSides", "Companion" =>
          some (.ext (.user (.tok 3)))
        | "androidx/compose/material/icons/Icons$AutoMirrored$Filled", "INSTANCE" =>
          some (.ext (.iconVector "Icons.AutoMirrored.Filled"))
        | "androidx/compose/material3/CardDefaults", "INSTANCE" =>
          some (.ext (.user (.tok 4)))
        | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable" =>
          some (.i32 0)
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt", "INSTANCE" =>
          some (.ext (.user (.tok 1)))
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt",
            "lambda$-509788279"
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt",
            "lambda$1457476407"
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt",
            "lambda$1950515645" =>
          some .null
        | "com/alexvanyo/composelife/ui/settings/SettingsCategory", "Companion" =>
          some (.ext (.user (.tok 2)))
        | "com/alexvanyo/composelife/ui/settings/resources/Strings", "INSTANCE" =>
          some (.ext (.user (.tok 0)))
        | _, _ => none)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt", "<init>", [recv] =>
        if recv.isRef && !recv.isNull then some (none, st.jvmHeap, st.heap) else none
      | _, _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/runtime/State", "getValue", [.ext (.user (.dpVal false dp))] =>
        some (some (.ext (.user (.dpVal true dp))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState", "getSettingsCategory",
          [.ext (.user (.objId 0 id))] =>
        (fslpLookupPaneState? st.heap.user id).map fun d =>
          (some (.ext (.user (.cat d.settingsCategory))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState", "isDetailVisible",
          [.ext (.user (.objId 0 id))] =>
        (fslpLookupPaneState? st.heap.user id).map fun d =>
          (some (.i32 (if d.isDetailVisible then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState", "isListVisible",
          [.ext (.user (.objId 0 id))] =>
        (fslpLookupPaneState? st.heap.user id).map fun d =>
          (some (.i32 (if d.isListVisible then 1 else 0)), st.jvmHeap, st.heap)
      | "java/lang/Iterable", "iterator", [.ext (.user (.catList cats))] =>
        let id := st.heap.user.nextIterId
        let u' : FslpUserHeap :=
          { st.heap.user with iters := (id, cats) :: st.heap.user.iters, nextIterId := id + 1 }
        some (some (.ext (.user (.objId 2 id))), st.jvmHeap, { st.heap with user := u' })
      | "java/util/Iterator", "hasNext", [.ext (.user (.objId 2 id))] =>
        (fslpLookupIter? st.heap.user id).map fun rem =>
          (some (.i32 (if rem.isEmpty then 0 else 1)), st.jvmHeap, st.heap)
      | "java/util/Iterator", "next", [.ext (.user (.objId 2 id))] =>
        match fslpLookupIter? st.heap.user id with
        | some (c :: rest) =>
          let u' : FslpUserHeap := { st.heap.user with iters := fslpUpdateIter st.heap.user.iters id rest }
          some (some (.ext (.user (.cat c))), st.jvmHeap, { st.heap with user := u' })
        | _ => none
      | "kotlin/jvm/functions/Function1", "invoke", [fnVal, .ext (.user (.cat c))] =>
        (extractStr? fnVal).map fun cbNm =>
          let u' : FslpUserHeap := { st.heap.user with lastCallback := some cbNm, lastSelectedCat := some c }
          (some (.ext .unitObj), st.jvmHeap, { st.heap with user := u' })
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match method.utf8ByteSize with
      | 4 =>
        match cls, method, args with
        | "androidx/compose/ui/Modifier$Companion", "then", [m1, m2] =>
          match extractMods? m1, extractMods? m2 with
          | some ms1, some ms2 => some (some (.ext (.modifier (ms1 ++ ms2))), st.jvmHeap, st.heap)
          | _, _ => none
        | _, _, _ => none
      | 10 =>
        match cls, method, args with
        | "androidx/compose/ui/unit/Dp", "unbox-impl", [.ext (.user (.dpVal true dp))] =>
          some (some (.f32 dp), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 13 =>
        match cls, method, args with
        | "androidx/compose/material3/MaterialTheme", "getTypography", [.ext .colorScheme, .ext .composer, .i32 _] =>
          some (some (.ext (.user (.tok 5))), st.jvmHeap, st.heap)
        | "androidx/compose/material3/Typography", "getTitleLarge", [.ext (.user (.tok 5))] =>
          some (some (.ext (.user (.tagged 2 "titleLarge"))), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 14 =>
        match cls, method, args with
        | "androidx/compose/foundation/layout/WindowInsetsSides$Companion", "getTop-JoeWqyM",
            [.ext (.user (.tok 3))] =>
          some (some (.i32 16), st.jvmHeap, st.heap)
        | "androidx/compose/material3/Typography", "getTitleMedium", [.ext (.user (.tok 5))] =>
          some (some (.ext (.user (.tagged 2 "titleMedium"))), st.jvmHeap, st.heap)
        | "androidx/compose/ui/Alignment$Companion", "getCenterStart", [.ext (.alignment "Companion")] =>
          some (some (.ext (.alignment "CenterStart")), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 18 =>
        match cls, method, args with
        | "androidx/compose/material3/CardDefaults", "cardColors-ro_MJ88",
            [.ext (.user (.tok 4)), .i64 containerColor, _, _, _, .ext .composer, .i32 _, .i32 _] =>
          some (some (.ext (.user (.cardColors containerColor))), st.jvmHeap, st.heap)
        | "androidx/compose/material3/ColorScheme", "getSurface-0d7_KjU", [.ext .colorScheme] =>
          some (some (.i64 fslpSurfaceColor), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 20 =>
        match cls, method, args with
        | "androidx/compose/foundation/ScrollState", "getCanScrollBackward", [.ext (.user (.objId 1 id))] =>
          (fslpLookupScrollCanBackward? st.heap.user id).map fun b =>
            (some (.i32 (if b then 1 else 0)), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 21 =>
        match cls, method, args with
        | "androidx/compose/foundation/layout/WindowInsetsSides$Companion", "getHorizontal-JoeWqyM",
            [.ext (.user (.tok 3))] =>
          some (some (.i32 15), st.jvmHeap, st.heap)
        | "androidx/compose/ui/Alignment$Companion", "getCenterHorizontally", [.ext (.alignment "Companion")] =>
          some (some (.ext (.alignment "CenterHorizontally")), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 25 =>
        match cls, method, args with
        | "androidx/compose/material3/ColorScheme", "getSurfaceVariant-0d7_KjU", [.ext .colorScheme] =>
          some (some (.i64 fslpSurfaceVariantColor), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 44 =>
        match cls, method, args with
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt",
            "getLambda$-509788279$ComposeLife_ui_settings", [.ext (.user (.tok 1))] =>
          match allocLambda st.heap fslpSingNeg509Sig [] with
          | (id, hp') =>
            some (some (.ext (.composableLambda 3785179017 fslpSingNeg509Sig id 2)), st.jvmHeap, hp')
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt",
            "getLambda$1457476407$ComposeLife_ui_settings", [.ext (.user (.tok 1))] =>
          match allocLambda st.heap fslpSing1457Sig [] with
          | (id, hp1) =>
            let (jh', hp') :=
              match st.jvmHeap.getStatic?
                  "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt"
                  "lambda$-509788279" with
              | some _ => (st.jvmHeap, hp1)
              | none =>
                match allocLambda hp1 fslpSingNeg509Sig [] with
                | (id1, hp2) =>
                  (st.jvmHeap.setStatic
                    "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt"
                    "lambda$-509788279"
                    (.ext (.composableLambda 3785179017 fslpSingNeg509Sig id1 2)),
                   hp2)
            some (some (.ext (.composableLambda 1457476407 fslpSing1457Sig id 3)), jh', hp')
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt",
            "getLambda$1950515645$ComposeLife_ui_settings", [.ext (.user (.tok 1))] =>
          match allocLambda st.heap fslpSing1950Sig [] with
          | (id, hp') =>
            some (some (.ext (.composableLambda 1950515645 fslpSing1950Sig id 2)), st.jvmHeap, hp')
        | _, _, _ => none
      | _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match method.utf8ByteSize with
      | 4 =>
        match cls, method, args with
        | "androidx/compose/material3/CardKt", "Card",
            [onClickVal, modVal, _, _, .ext (.user (.cardColors color)), _, _, _, contentVal,
              .ext .composer, .i32 _, .i32 dfltMask] =>
          if (dfltMask &&& 273) != 0 then none
          else
            match extractStr? onClickVal, extractDefaultedMods? dfltMask 2 modVal,
                fslpExtractLambda st.heap contentVal 3 with
            | some clickNm, some ms, some (t, cs) =>
              match runChild t cs [.ext .columnScope, .ext .composer, .i32 0] st.jvmHeap st.heap with
              | some (childNodes, jh1, hp1) =>
                let node := UiNode.custom "Card"
                  [("onClick", clickNm), ("containerColor", fslpColorTokenName color)] ms childNodes
                some (none, jh1, emitNode hp1 node)
              | none => none
            | _, _, _ => none
        | _, _, _ => none
      | 7 =>
        match cls, method, args with
        | "androidx/compose/foundation/layout/PaddingKt", "padding",
            [modVal, .ext (.user (.tagged 1 pv))] =>
          (extractMods? modVal).map fun ms =>
            (some (.ext (.modifier (ms ++ [.custom "paddingValues" [pv]]))), st.jvmHeap, st.heap)
        | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getBack",
            [.ext (.user (.tok 0))] =>
          some (some (.ext (.user (.tagged 0 "Back"))), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 8 =>
        match cls, method, args with
        | "com/alexvanyo/composelife/ui/settings/SettingsCategory_jbKt", "getTitle",
            [.ext (.user (.cat c)), .ext .composer, .i32 _] =>
          some (some (.str c.title), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 10 =>
        match cls, method, args with
        | "com/alexvanyo/composelife/ui/settings/SettingsCategory_desktopKt", "get_values",
            [.ext (.user (.tok 2))] =>
          some (some (.ext (.user (.catList FslpCategory.all))), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 11 =>
        match cls, method, args with
        | "androidx/compose/ui/semantics/SemanticsPropertiesKt", "setSelected",
            [.ext (.user (.tok 6)), bVal] =>
          (extractBool? bVal).map fun b =>
            (none, st.jvmHeap, { st.heap with user := { st.heap.user with selectedSem := some b } })
        | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getSettings",
            [.ext (.user (.tok 0))] =>
          some (some (.ext (.user (.tagged 0 "Settings"))), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 12 =>
        match cls, method, args with
        | "androidx/compose/foundation/layout/WindowInsetsKt", "only-bOOhFvg",
            [.ext (.windowInsets wi), .i32 sides] =>
          some (some (.ext (.windowInsets (wi ++ ".only(" ++ fslpSidesLabel sides ++ ")"))), st.jvmHeap, st.heap)
        | "androidx/compose/foundation/layout/WindowInsetsSides", "plus-gK_yJZ4", [.i32 a, .i32 b] =>
          some (some (.i32 (a ||| b)), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 13 =>
        match cls, method, args with
        | "com/alexvanyo/composelife/ui/settings/SettingsCategory_jbKt", "getFilledIcon",
            [.ext (.user (.cat c)), .ext .composer, .i32 _] =>
          some (some (.ext (.iconVector c.filledIcon)), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 14 =>
        match cls, method, args with
        | "androidx/compose/foundation/layout/SizeKt", "height-3ABfNKs", [modVal, .f32 dp] =>
          (extractMods? modVal).map fun ms =>
            (some (.ext (.modifier (ms ++ [.sizeDp dp.toBits]))), st.jvmHeap, st.heap)
        | "androidx/compose/foundation/layout/WindowInsets_notMobileKt", "getSafeDrawing",
            [.ext (.windowInsets "Companion"), .ext .composer, .i32 _] =>
          some (some (.ext (.windowInsets "safeDrawing")), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 15 =>
        match cls, method, args with
        | "androidx/compose/foundation/layout/PaddingKt", "padding-3ABfNKs", [modVal, .f32 dp] =>
          (extractMods? modVal).map fun ms =>
            (some (.ext (.modifier (ms ++ [.paddingHorizontalDp dp.toBits dp.toBits]))), st.jvmHeap, st.heap)
        | "androidx/compose/material3/SurfaceKt", "Surface-T9BRK9s",
            [modVal, .ext (.user (.shape shapeBits)), _, _, .f32 tonalElev, _, _, contentVal,
              .ext .composer, .i32 _, .i32 dfltMask] =>
          if (dfltMask &&& 146) != 0 then none
          else
            match extractDefaultedMods? dfltMask 1 modVal, fslpExtractLambda st.heap contentVal 2 with
            | some ms, some (t, cs) =>
              match runChild t cs [.ext .composer, .i32 0] st.jvmHeap st.heap with
              | some (childNodes, jh1, hp1) =>
                let node := UiNode.custom "Surface" []
                  (ms ++ [.widthDp shapeBits, .sizeDp tonalElev.toBits]) childNodes
                some (none, jh1, emitNode hp1 node)
              | none => none
            | _, _ => none
        | "com/alexvanyo/composelife/ui/settings/SettingsCategory_jbKt", "getOutlinedIcon",
            [.ext (.user (.cat c)), .ext .composer, .i32 _] =>
          some (some (.ext (.iconVector c.outlinedIcon)), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 16 =>
        match cls, method, args with
        | "androidx/compose/material3/ScaffoldKt", "Scaffold-TvnljyQ",
            [modVal, topBarVal, _, _, _, _, _, _, _, contentVal, .ext .composer, .i32 _, .i32 dfltMask] =>
          if (dfltMask &&& 514) != 0 then none
          else
            match extractDefaultedMods? dfltMask 1 modVal,
                fslpExtractLambda st.heap topBarVal 2,
                fslpExtractLambda st.heap contentVal 3 with
            | some ms, some (tTop, csTop), some (tBody, csBody) =>
              match runChild tTop csTop [.ext .composer, .i32 0] st.jvmHeap st.heap with
              | none => none
              | some (topNodes, jh1, hp1) =>
                match runChild tBody csBody
                    [.ext (.user (.tagged 1 "innerPadding")), .ext .composer, .i32 0] jh1 hp1 with
                | none => none
                | some (bodyNodes, jh2, hp2) =>
                  let node := UiNode.custom "Scaffold" [] ms
                    [.custom "ScaffoldTopBar" [] [] topNodes,
                     .custom "ScaffoldContent" [] [] bodyNodes]
                  some (none, jh2, emitNode hp2 node)
            | _, _, _ => none
        | _, _, _ => none
      | 18 =>
        match cls, method, args with
        | "androidx/compose/foundation/layout/WindowInsetsPadding_skikoKt", "safeDrawingPadding", [modVal] =>
          (extractMods? modVal).map fun ms =>
            (some (.ext (.modifier (ms ++ [.custom "safeDrawingPadding" []]))), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 19 =>
        match cls, method, args with
        | "androidx/compose/foundation/ScrollKt", "rememberScrollState",
            [.i32 _, .ext .composer, .i32 _, .i32 _] =>
          some (some (.ext (.user (.objId 1 0))), st.jvmHeap, st.heap)
        | "androidx/compose/foundation/layout/ColumnKt", "columnMeasurePolicy",
            [_, _, .ext .composer, .i32 _] =>
          some (some (.ext (.measurePolicy "Column")), st.jvmHeap, st.heap)
        | "androidx/compose/foundation/layout/WindowInsetsPaddingKt", "consumeWindowInsets",
            [modVal, .ext (.user (.tagged 1 pv))] =>
          (extractMods? modVal).map fun ms =>
            (some (.ext (.modifier (ms ++ [.custom "consumeWindowInsets" [pv]]))), st.jvmHeap, st.heap)
        | "androidx/compose/foundation/layout/WindowInsetsPaddingKt", "windowInsetsPadding",
            [modVal, .ext (.windowInsets wi)] =>
          (extractMods? modVal).map fun ms =>
            (some (.ext (.modifier (ms ++ [.custom "windowInsetsPadding" [wi]]))), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 20 =>
        match cls, method, args with
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt", "SettingsCategoryList", _ =>
          onSettingsCategoryList args st.jvmHeap st.heap
        | _, _, _ => none
      | 22 =>
        match cls, method, args with
        | "androidx/compose/foundation/ScrollKt", "verticalScroll$default",
            [modVal, .ext (.user (.objId 1 _)), _, _, _, .i32 _, handler] =>
          if !handler.isNull then none
          else
            (extractMods? modVal).map fun ms =>
              (some (.ext (.modifier (ms ++ [.custom "verticalScroll" []]))), st.jvmHeap, st.heap)
        | "androidx/compose/foundation/layout/SizeKt", "sizeIn-qDBjuR0$default",
            [modVal, _, .f32 minH, _, _, .i32 mask, handler] =>
          if !handler.isNull then none
          else
            (extractMods? modVal).map fun ms =>
              let attr := if (mask &&& 2) == 0 then ModAttr.sizeDp minH.toBits else ModAttr.custom "sizeIn" []
              (some (.ext (.modifier (ms ++ [attr]))), st.jvmHeap, st.heap)
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt", "SettingsCategoryButton", _ =>
          onSettingsCategoryButton args st.jvmHeap st.heap
        | _, _, _ => none
      | 24 =>
        match cls, method, args with
        | "androidx/compose/animation/core/AnimateAsStateKt", "animateDpAsState-AjpBEmI",
            [.f32 dp, _, _, _, .ext .composer, .i32 _, .i32 dfltMask] =>
          if (dfltMask &&& 1) != 0 then none
          else some (some (.ext (.user (.dpVal false dp))), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 26 =>
        match cls, method, args with
        | "androidx/compose/foundation/shape/RoundedCornerShapeKt", "RoundedCornerShape-0680j_4", [.f32 dp] =>
          some (some (.ext (.user (.shape dp.toBits))), st.jvmHeap, st.heap)
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt", "FullscreenSettingsListPane", _ =>
          some (none, st.jvmHeap, recordRecompose st.heap args)
        | _, _, _ => none
      | 27 =>
        match cls, method, args with
        | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
            "parameterizedStringResource", [.ext (.user (.tagged 0 k)), .ext .composer, .i32 _] =>
          some (some (.str k), st.jvmHeap, st.heap)
        | _, _, _ => none
      | 31 =>
        match cls, method, args with
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt", "SettingsCategoryList$lambda$0$0",
            [stateVal] =>
          onElevationDelegate stateVal st.jvmHeap st.heap
        | _, _, _ => none
      | _ => none)
    (invokeComposableLambda := fun target caps extraArgs jh hp =>
      match runChild target caps extraArgs jh hp with
      | some (ns, jh', hp1) =>
        let hp2 :=
          match hp1.frameStack with
          | f :: rest => { hp1 with frameStack := { f with children := f.children ++ ns } :: rest }
          | [] => { hp1 with rootNodes := hp1.rootNodes ++ ns }
        some (jh', hp2)
      | none => none)
  { h0 with
    beqExt := fun a b =>
      match a, b with
      | .user (.cat c1), .user (.cat c2) => c1 == c2
      | _, _ => h0.beqExt a b }

/-- Base (leaf) hooks: fail closed on nested composable lambdas and record recomposition calls. -/
def fslpBaseHooks : Jvm.JvmHooks FslpExt FslpHeap :=
  fslpHooks (fun _ _ _ _ _ => none)

private def fslpThreadChild (hooks : Jvm.JvmHooks FslpExt FslpHeap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (slots : List (Nat × FslpVal)) (jh : Jvm.JvmHeap FslpExt) (hp : FslpHeap) :
    Option (List UiNode × Jvm.JvmHeap FslpExt × FslpHeap) :=
  match hp with
  | ⟨comp, fs, rn, lams, nlam, nis, sk, usl, rc, ra, cd, ts, _⟩ =>
    let innerHp : FslpHeap := ⟨comp, [], [], lams, nlam, nis, sk, usl, rc, ra, cd, ts, hp.user⟩
    match Jvm.runJvmResFast hooks fuel prog 0 prog (initComposeState slots innerHp jh) with
    | some (_, ⟨_, _, _, endJh, ⟨endComp, _, endRn, endLams, endNlam, endNis, _, _, _, _, _, _, endU⟩⟩) =>
      let hp' : FslpHeap := ⟨endComp, fs, rn, endLams, endNlam, endNis, sk, usl, rc, ra, cd, ts, endU⟩
      some (endRn, endJh, hp')
    | none => none

/-- Unified compositional child slot dispatcher across all disjoint composable lambda targets:
    - executes real lifted leaf singletons (`-509788279`, `1950515645`)
    - records exact captured arguments for mid/top-level composable slots (`Card`, `TooltipBox`,
      `Surface`, `Scaffold`), each of which is verified directly by its own `Jvm.runJvmRes` theorem. -/
def fslpExecUiSlot (target : String) (caps extraArgs : List FslpVal)
    (jh : Jvm.JvmHeap FslpExt) (hp : FslpHeap) :
    Option (List UiNode × Jvm.JvmHeap FslpExt × FslpHeap) :=
  if target == fslpSingNeg509Sig then
    fslpThreadChild fslpBaseHooks 80
      ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda__509788279__lambda_0_prog
      (argsToLocalSlots (caps ++ extraArgs)) jh hp
  else if target == fslpSing1950Sig then
    fslpThreadChild fslpBaseHooks 80
      ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda_1950515645__lambda_0_prog
      (argsToLocalSlots (caps ++ extraArgs)) jh hp
  else if target == fslpBtnLam1Sig then
    match caps with
    | [.ext (.iconVector vec), .str title] =>
      some ([.custom "ButtonContentSlot" [("icon", vec), ("title", title)] [] []], jh, hp)
    | _ => none
  else if target == fslpSing1457Sig then
    match caps with
    | [] => some ([.custom "BackTooltipSlot" [] [] []], jh, hp)
    | _ => none
  else if target == fslpListLam01000Sig then
    match caps with
    | [onBackVal] =>
      (extractStr? onBackVal).map fun ob =>
        ([.custom "BackIconButtonSlot" [("onBack", ob)] [] []], jh, hp)
    | _ => none
  else if target == fslpListLam01Sig then
    match caps with
    | [showFloatVal, onBackVal] =>
      match extractBool? showFloatVal, extractStr? onBackVal with
      | some sf, some ob =>
        some ([.custom "TopBarBoxSlot"
          [("showFloatingAppBar", if sf then "true" else "false"),
           ("onBack", ob)] [] []], jh, hp)
      | _, _ => none
    | _ => none
  else if target == fslpListLam0Sig then
    match caps with
    | [.ext (.user (.objId 1 _)), .i32 sf, onBackVal] =>
      (extractStr? onBackVal).map fun ob =>
        ([.custom "TopBarSlot" [("onBack", ob)] [.widthDp sf] []], jh, hp)
    | _ => none
  else if target == fslpListLam1Sig then
    match caps with
    | [.ext (.user (.objId 1 _)), .i32 ss, .ext (.user (.cat c)), setCatVal] =>
      (extractStr? setCatVal).map fun sc =>
        ([.custom "ContentSlot" [("currentCategory", c.title), ("setCat", sc)] [.widthDp ss] []], jh, hp)
    | _ => none
  else none

private def fslpRunElevationDelegate (stateVal : FslpVal)
    (jh : Jvm.JvmHeap FslpExt) (hp : FslpHeap) :
    Option (Option FslpVal × Jvm.JvmHeap FslpExt × FslpHeap) :=
  evalLiftedStatic fslpBaseHooks 30
    FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_0_prog [stateVal] jh hp

private def fslpEmitCategoryButtonStub (args : List FslpVal)
    (jh : Jvm.JvmHeap FslpExt) (hp : FslpHeap) :
    Option (Option FslpVal × Jvm.JvmHeap FslpExt × FslpHeap) :=
  match args with
  | [.ext (.user (.cat c)), .i32 ss, isCurVal, onClickVal, .ext .composer, .i32 _] =>
    match extractBool? isCurVal, extractStr? onClickVal with
    | some ic, some clk =>
      let node := UiNode.custom "SettingsCategoryButton"
        [("category", c.title),
         ("isCurrent", if ic then "true" else "false"),
         ("onClick", clk)] [.widthDp ss] []
      some (none, jh, emitNode hp node)
    | _, _ => none
  | _ => none

private def fslpEmitCategoryListStub (args : List FslpVal)
    (jh : Jvm.JvmHeap FslpExt) (hp : FslpHeap) :
    Option (Option FslpVal × Jvm.JvmHeap FslpExt × FslpHeap) :=
  match args with
  | [.ext (.user (.cat c)), showSelVal, .ext (.user (.objId 1 _)),
      setCatVal, showFloatVal, onBackVal, modVal, .ext .composer, .i32 _, .i32 dfltMask] =>
    if (dfltMask &&& 63) != 0 then none
    else
      match extractBool? showSelVal, extractStr? setCatVal, extractBool? showFloatVal,
          extractStr? onBackVal, extractDefaultedMods? dfltMask 64 modVal with
      | some ss, some sc, some sf, some ob, some ms =>
        let node := UiNode.custom "SettingsCategoryList"
          [("currentCategory", c.title),
           ("showSelected", if ss then "true" else "false"),
           ("setCat", sc),
           ("showFloatingAppBar", if sf then "true" else "false"),
           ("onBack", ob)] ms []
        some (none, jh, emitNode hp node)
      | _, _, _, _, _ => none
  | _ => none

/-- Unified compositional UI hooks for all non-recomposition composable executions. -/
def fslpUiHooks : Jvm.JvmHooks FslpExt FslpHeap :=
  fslpHooks fslpExecUiSlot
    (onElevationDelegate := fslpRunElevationDelegate)
    (onSettingsCategoryButton := fslpEmitCategoryButtonStub)
    (onSettingsCategoryList := fslpEmitCategoryListStub)

/-! ### Expected declarative UI-tree specifications -/

def fslpExpectedButtonRow (iconVec title : String) : UiNode :=
  .layout "Row"
    [.sizeDp (Jvm.i32ToFloat32 64).toBits,
     .paddingHorizontalDp (Jvm.i32ToFloat32 16).toBits (Jvm.i32ToFloat32 16).toBits]
    [.icon iconVec none [], .text title [.weight (Float32.ofBits 1065353216).toBits]]

def fslpExpectedCategoryCardSlot (cat : FslpCategory) (showSelected isCurrent : Bool)
    (onClick : String) : UiNode :=
  let isVisSel := showSelected && isCurrent
  .custom "Card"
    [("onClick", onClick),
     ("containerColor", if isVisSel then "surfaceVariant" else "surface")]
    [.semanticsLambda false fslpBtnLam00Sig]
    [.custom "ButtonContentSlot"
      [("icon", if isVisSel then cat.filledIcon else cat.outlinedIcon),
       ("title", cat.title)] [] []]

def fslpExpectedTopBarBox (showFloatingAppBar : Bool) (onBack : String) : UiNode :=
  let outerMods : List ModAttr :=
    [.fillMaxWidth none] ++
    (if showFloatingAppBar then [] else [.custom "windowInsetsPadding" ["safeDrawing.only(Horizontal+Top)"]]) ++
    [.sizeDp (Jvm.i32ToFloat32 64).toBits]
  .layout "Box" outerMods
    [.layout "Box" [.align "CenterStart"]
       [.tooltipBox [.custom "BackTooltipSlot" [] [] []] []
          [.custom "BackIconButtonSlot" [("onBack", onBack)] [] []]],
     .text "Settings" [.align "Center"]]

def fslpExpectedTopBarSurface (isElevated showFloatingAppBar : Bool) (onBack : String) : UiNode :=
  let surfaceMods : List ModAttr :=
    (if showFloatingAppBar then
       [.custom "windowInsetsPadding" ["safeDrawing.only(Horizontal+Top)"],
        .paddingHorizontalDp (Jvm.i32ToFloat32 4).toBits (Jvm.i32ToFloat32 4).toBits]
     else []) ++
    [.widthDp (Jvm.i32ToFloat32 (if showFloatingAppBar then 16 else 0)).toBits,
     .sizeDp (Jvm.i32ToFloat32 (if isElevated then 3 else 0)).toBits]
  .custom "Surface" [] surfaceMods
    [.custom "TopBarBoxSlot"
      [("showFloatingAppBar", if showFloatingAppBar then "true" else "false"),
       ("onBack", onBack)] [] []]

def fslpExpectedListColumnStub (currentCat : FslpCategory) (showSelected : Bool) : UiNode :=
  .layout "Column"
    [.fillMaxSize none,
     .custom "verticalScroll" [],
     .custom "paddingValues" ["innerPadding"],
     .custom "consumeWindowInsets" ["innerPadding"],
     .paddingHorizontalDp (Jvm.i32ToFloat32 8).toBits (Jvm.i32ToFloat32 0).toBits,
     .custom "safeDrawingPadding" []]
    (FslpCategory.all.map fun c =>
      .custom "SettingsCategoryButton"
        [("category", c.title),
         ("isCurrent", if c == currentCat then "true" else "false"),
         ("onClick", fslpListLam10000Sig)]
        [.widthDp (if showSelected then 1 else 0)] [])

private def fslpPaneInitHeap (currentCat : FslpCategory) (isListVisible isDetailVisible : Bool) :
    FslpHeap :=
  { user :=
      { listPaneStates := [(0, { settingsCategory := currentCat,
                                 isListVisible := isListVisible,
                                 isDetailVisible := isDetailVisible })] } }

private def fslpPaneInitState (currentCat : FslpCategory)
    (isListVisible isDetailVisible : Bool)
    (hp : FslpHeap := fslpPaneInitHeap currentCat isListVisible isDetailVisible)
    (jh : Jvm.JvmHeap FslpExt := {}) : Jvm.JvmState FslpExt FslpHeap :=
  initComposeState
    [(0, .ext (.user (.objId 0 0))),
     (1, .ext (.lambda "setCat" 0 1)),
     (2, .ext (.lambda "onBack" 0 0)),
     (3, .ext (.modifier [])),
     (4, .ext .composer),
     (5, .i32 0),
     (6, .i32 0)]
    hp jh

private def fslpRunTwoPass (currentCat : FslpCategory)
    (isListVisible isDetailVisible : Bool) :
    Option (FslpVal × List UiNode × Bool × FslpVal × Bool × List UiNode) :=
  match Jvm.runJvmResFast fslpUiHooks 300
      FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog 0
      FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog
      (fslpPaneInitState currentCat isListVisible isDetailVisible) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast fslpUiHooks 300
        FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog 0
        FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog
        (fslpPaneInitState currentCat isListVisible isDetailVisible
          (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) =>
      some (r1, st1.heap.rootNodes, st1.heap.updateScopeLambda.isSome,
            r2, st2.heap.skipped, st2.heap.rootNodes)

/-! ### Shared evaluation bundles (two parallel kernel workers sharing WHNF caches) -/

private theorem fslp_bundle_base (dp : Float32) (cat : FslpCategory)
    (showSelected isCurrent showFloating : Bool) (changed defMask : UInt32) (iconVec title : String) :
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 10 ComposableSingletons_FullscreenSettingsListPaneKt_init_prog
        (initComposeState [(0, .ext (.user (.tok 1)))]) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 60 ComposableSingletons_FullscreenSettingsListPaneKt_clinit_prog
        (initComposeState []) = some (.unit, endSt) ∧
      (∃ st1,
        Jvm.runJvmRes fslpBaseHooks 20
          ComposableSingletons_FullscreenSettingsListPaneKt_getLambda__509788279_ComposeLife_ui_settings_prog
          (initComposeState [(0, .ext (.user (.tok 1)))] default endSt.jvmHeap) =
          some (.ext (.composableLambda 3785179017 fslpSingNeg509Sig 0 2), st1)) ∧
      (∃ st2,
        Jvm.runJvmRes fslpBaseHooks 20
          ComposableSingletons_FullscreenSettingsListPaneKt_getLambda_1457476407_ComposeLife_ui_settings_prog
          (initComposeState [(0, .ext (.user (.tok 1)))] default endSt.jvmHeap) =
          some (.ext (.composableLambda 1457476407 fslpSing1457Sig 0 3), st2)) ∧
      (∃ st3,
        Jvm.runJvmRes fslpBaseHooks 20
          ComposableSingletons_FullscreenSettingsListPaneKt_getLambda_1950515645_ComposeLife_ui_settings_prog
          (initComposeState [(0, .ext (.user (.tok 1)))] default endSt.jvmHeap) =
          some (.ext (.composableLambda 1950515645 fslpSing1950Sig 0 2), st3))) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 80
        ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda__509788279__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)] (fslpLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "Back" []]) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 80
        ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda_1950515645__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)] (fslpLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.icon "Icons.AutoMirrored.Filled.ArrowBack" (some "Back") []]) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 30
        FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_0_prog
        (initComposeState [(0, .ext (.user (.dpVal false dp)))]) =
        some (.f32 dp, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 20
        FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_1_0_0_0_0_prog
        (initComposeState [(0, .ext (.lambda "setCat" 0 1)), (1, .ext (.user (.cat cat)))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.lastCallback = some "setCat" ∧
      endSt.heap.user.lastSelectedCat = some cat) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 20
        FullscreenSettingsListPaneKt_SettingsCategoryButton_lambda_0_0_prog
        (initComposeState
          [(0, .i32 (if showSelected then 1 else 0)),
           (1, .i32 (if isCurrent then 1 else 0)),
           (2, .ext (.user (.tok 6)))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.selectedSem = (if showSelected then some isCurrent else none)) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 30
        FullscreenSettingsListPaneKt_FullscreenSettingsListPane_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.objId 0 0))),
           (1, .ext (.lambda "setCat" 0 1)),
           (2, .ext (.lambda "onBack" 0 0)),
           (3, .ext (.modifier [])),
           (4, .i32 changed),
           (5, .i32 defMask),
           (6, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.objId 0 0)), .ext (.lambda "setCat" 0 1), .ext (.lambda "onBack" 0 0),
          .ext (.modifier []), .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)),
          .i32 defMask]]) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 30
        FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_2_prog
        (initComposeState
          [(0, .ext (.user (.cat cat))),
           (1, .i32 (if showSelected then 1 else 0)),
           (2, .ext (.user (.objId 1 0))),
           (3, .ext (.lambda "setCat" 0 1)),
           (4, .i32 (if showFloating then 1 else 0)),
           (5, .ext (.lambda "onBack" 0 0)),
           (6, .ext (.modifier [])),
           (7, .i32 changed),
           (8, .i32 defMask),
           (9, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.cat cat)),
          .i32 (if showSelected then 1 else 0),
          .ext (.user (.objId 1 0)),
          .ext (.lambda "setCat" 0 1),
          .i32 (if showFloating then 1 else 0),
          .ext (.lambda "onBack" 0 0),
          .ext (.modifier []),
          .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1)),
          .i32 defMask]]) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 30
        FullscreenSettingsListPaneKt_SettingsCategoryButton_lambda_2_prog
        (initComposeState
          [(0, .ext (.user (.cat cat))),
           (1, .i32 (if showSelected then 1 else 0)),
           (2, .i32 (if isCurrent then 1 else 0)),
           (3, .ext (.lambda "onClick" 0 0)),
           (4, .i32 changed),
           (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.cat cat)),
          .i32 (if showSelected then 1 else 0),
          .i32 (if isCurrent then 1 else 0),
          .ext (.lambda "onClick" 0 0),
          .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1))]]) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 360
        FullscreenSettingsListPaneKt_SettingsCategoryButton_lambda_1_prog
        (initComposeState
          [(0, .ext (.iconVector iconVec)), (1, .str title),
           (2, .ext .columnScope), (3, .ext .composer), (4, .i32 0)]
          (fslpLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [fslpExpectedButtonRow iconVec title]) := by
  refine ⟨⟨_, rfl⟩, ⟨_, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩,
    runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl,
    runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl,
    ⟨_, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ?_,
    ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
    runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl⟩
  cases showSelected
  · exact ⟨_, rfl, rfl⟩
  · cases isCurrent <;> exact ⟨_, rfl, rfl⟩

private theorem fslp_bundle_a (cat : FslpCategory) (showSelected isCurrent : Bool) :
    (∃ endSt,
      Jvm.runJvmRes fslpUiHooks 120
        ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda_1457476407__lambda_0_prog
        (initComposeState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]
          (fslpLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.plainTooltip [] [.text "Back" []]]) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpUiHooks 100
        FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_1_0_0_0_prog
        (initComposeState
          [(0, .ext (.lambda "onBack" 0 0)), (1, .ext .composer), (2, .i32 0)]
          (fslpLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.iconButton "onBack" [] [.icon "Icons.AutoMirrored.Filled.ArrowBack" (some "Back") []]]) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpUiHooks 340
        FullscreenSettingsListPaneKt_SettingsCategoryButton_prog
        (initComposeState
          [(0, .ext (.user (.cat cat))),
           (1, .i32 (if showSelected then 1 else 0)),
           (2, .i32 (if isCurrent then 1 else 0)),
           (3, .ext (.lambda "onClick" 0 0)),
           (4, .ext .composer),
           (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [fslpExpectedCategoryCardSlot cat showSelected isCurrent "onClick"] ∧
      endSt.heap.updateScopeLambda.isSome = true) := by
  refine ⟨runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl,
    runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl, ?_⟩
  cases showSelected
  · exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl
  · cases isCurrent <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

/-! ### Public verification theorems covering all 22 lifted programs -/

/-- Part 1 (8 programs): `ComposableSingletons$FullscreenSettingsListPaneKt` `<init>`, `<clinit>`,
    all 3 `getLambda$*$ComposeLife_ui_settings` getters, and all 3 singleton composable lambdas. -/
theorem fslp_singletons_all_equiv :
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 10 ComposableSingletons_FullscreenSettingsListPaneKt_init_prog
        (initComposeState [(0, .ext (.user (.tok 1)))]) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 60 ComposableSingletons_FullscreenSettingsListPaneKt_clinit_prog
        (initComposeState []) = some (.unit, endSt) ∧
      (∃ st1,
        Jvm.runJvmRes fslpBaseHooks 20
          ComposableSingletons_FullscreenSettingsListPaneKt_getLambda__509788279_ComposeLife_ui_settings_prog
          (initComposeState [(0, .ext (.user (.tok 1)))] default endSt.jvmHeap) =
          some (.ext (.composableLambda 3785179017 fslpSingNeg509Sig 0 2), st1)) ∧
      (∃ st2,
        Jvm.runJvmRes fslpBaseHooks 20
          ComposableSingletons_FullscreenSettingsListPaneKt_getLambda_1457476407_ComposeLife_ui_settings_prog
          (initComposeState [(0, .ext (.user (.tok 1)))] default endSt.jvmHeap) =
          some (.ext (.composableLambda 1457476407 fslpSing1457Sig 0 3), st2)) ∧
      (∃ st3,
        Jvm.runJvmRes fslpBaseHooks 20
          ComposableSingletons_FullscreenSettingsListPaneKt_getLambda_1950515645_ComposeLife_ui_settings_prog
          (initComposeState [(0, .ext (.user (.tok 1)))] default endSt.jvmHeap) =
          some (.ext (.composableLambda 1950515645 fslpSing1950Sig 0 2), st3))) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 80
        ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda__509788279__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)] (fslpLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "Back" []]) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 80
        ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda_1950515645__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)] (fslpLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.icon "Icons.AutoMirrored.Filled.ArrowBack" (some "Back") []]) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpUiHooks 120
        ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda_1457476407__lambda_0_prog
        (initComposeState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]
          (fslpLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.plainTooltip [] [.text "Back" []]]) :=
  let hb := fslp_bundle_base (Float32.ofBits 0) .algorithm false false false 0 0 "" ""
  ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, (fslp_bundle_a .algorithm false false).1⟩

/-- Part 2 (6 programs): All leaf helper and `updateScope` recomposition lambdas in
    `FullscreenSettingsListPaneKt`. -/
theorem fslp_leaf_and_recompose_lambdas_equiv
    (dp : Float32) (cat : FslpCategory) (showSelected isCurrent showFloating : Bool)
    (changed defMask : UInt32) :
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 30
        FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_0_prog
        (initComposeState [(0, .ext (.user (.dpVal false dp)))]) =
        some (.f32 dp, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 20
        FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_1_0_0_0_0_prog
        (initComposeState [(0, .ext (.lambda "setCat" 0 1)), (1, .ext (.user (.cat cat)))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.lastCallback = some "setCat" ∧
      endSt.heap.user.lastSelectedCat = some cat) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 20
        FullscreenSettingsListPaneKt_SettingsCategoryButton_lambda_0_0_prog
        (initComposeState
          [(0, .i32 (if showSelected then 1 else 0)),
           (1, .i32 (if isCurrent then 1 else 0)),
           (2, .ext (.user (.tok 6)))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.selectedSem = (if showSelected then some isCurrent else none)) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 30
        FullscreenSettingsListPaneKt_FullscreenSettingsListPane_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.objId 0 0))),
           (1, .ext (.lambda "setCat" 0 1)),
           (2, .ext (.lambda "onBack" 0 0)),
           (3, .ext (.modifier [])),
           (4, .i32 changed),
           (5, .i32 defMask),
           (6, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.objId 0 0)), .ext (.lambda "setCat" 0 1), .ext (.lambda "onBack" 0 0),
          .ext (.modifier []), .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)),
          .i32 defMask]]) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 30
        FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_2_prog
        (initComposeState
          [(0, .ext (.user (.cat cat))),
           (1, .i32 (if showSelected then 1 else 0)),
           (2, .ext (.user (.objId 1 0))),
           (3, .ext (.lambda "setCat" 0 1)),
           (4, .i32 (if showFloating then 1 else 0)),
           (5, .ext (.lambda "onBack" 0 0)),
           (6, .ext (.modifier [])),
           (7, .i32 changed),
           (8, .i32 defMask),
           (9, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.cat cat)),
          .i32 (if showSelected then 1 else 0),
          .ext (.user (.objId 1 0)),
          .ext (.lambda "setCat" 0 1),
          .i32 (if showFloating then 1 else 0),
          .ext (.lambda "onBack" 0 0),
          .ext (.modifier []),
          .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1)),
          .i32 defMask]]) ∧
    (∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 30
        FullscreenSettingsListPaneKt_SettingsCategoryButton_lambda_2_prog
        (initComposeState
          [(0, .ext (.user (.cat cat))),
           (1, .i32 (if showSelected then 1 else 0)),
           (2, .i32 (if isCurrent then 1 else 0)),
           (3, .ext (.lambda "onClick" 0 0)),
           (4, .i32 changed),
           (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.cat cat)),
          .i32 (if showSelected then 1 else 0),
          .i32 (if isCurrent then 1 else 0),
          .ext (.lambda "onClick" 0 0),
          .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1))]]) :=
  let hb := fslp_bundle_base dp cat showSelected isCurrent showFloating changed defMask "" ""
  ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
   hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1⟩

/-- Part 3 (8 programs): `SettingsCategoryButton$lambda$1` emits `Row [Icon, Text]` for any icon/title. -/
theorem fslp_buttonContent_equiv (iconVec title : String) :
    ∃ endSt,
      Jvm.runJvmRes fslpBaseHooks 360
        FullscreenSettingsListPaneKt_SettingsCategoryButton_lambda_1_prog
        (initComposeState
          [(0, .ext (.iconVector iconVec)), (1, .str title),
           (2, .ext .columnScope), (3, .ext .composer), (4, .i32 0)]
          (fslpLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [fslpExpectedButtonRow iconVec title] :=
  (fslp_bundle_base (Float32.ofBits 0) .algorithm false false false 0 0 iconVec title).2.2.2.2.2.2.2.2.2.2

theorem fslp_settingsCategoryButton_equiv (cat : FslpCategory) (showSelected isCurrent : Bool) :
    ∃ endSt,
      Jvm.runJvmRes fslpUiHooks 340
        FullscreenSettingsListPaneKt_SettingsCategoryButton_prog
        (initComposeState
          [(0, .ext (.user (.cat cat))),
           (1, .i32 (if showSelected then 1 else 0)),
           (2, .i32 (if isCurrent then 1 else 0)),
           (3, .ext (.lambda "onClick" 0 0)),
           (4, .ext .composer),
           (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [fslpExpectedCategoryCardSlot cat showSelected isCurrent "onClick"] ∧
      endSt.heap.updateScopeLambda.isSome = true :=
  (fslp_bundle_a cat showSelected isCurrent).2.2

theorem fslp_backIconButton_equiv :
    ∃ endSt,
      Jvm.runJvmRes fslpUiHooks 100
        FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_1_0_0_0_prog
        (initComposeState
          [(0, .ext (.lambda "onBack" 0 0)), (1, .ext .composer), (2, .i32 0)]
          (fslpLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.iconButton "onBack" [] [.icon "Icons.AutoMirrored.Filled.ArrowBack" (some "Back") []]] :=
  (fslp_bundle_a .algorithm false false).2.1

theorem fslp_topBarBox_equiv (showFloatingAppBar : Bool) :
    ∃ endSt,
      Jvm.runJvmRes fslpUiHooks 600
        FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_1_prog
        (initComposeState
          [(0, .i32 (if showFloatingAppBar then 1 else 0)),
           (1, .ext (.lambda "onBack" 0 0)),
           (2, .ext .composer),
           (3, .i32 0)]
          (fslpLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [fslpExpectedTopBarBox showFloatingAppBar "onBack"] := by
  cases showFloatingAppBar <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem fslp_topBarSurface_equiv (isElevated showFloatingAppBar : Bool) :
    ∃ endSt,
      Jvm.runJvmRes fslpUiHooks 250
        FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.objId 1 0))),
           (1, .i32 (if showFloatingAppBar then 1 else 0)),
           (2, .ext (.lambda "onBack" 0 0)),
           (3, .ext .composer),
           (4, .i32 0)]
          (fslpLambdaInitHeap { scrollCanBackward := [(0, isElevated)] })) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [fslpExpectedTopBarSurface isElevated showFloatingAppBar "onBack"] := by
  cases isElevated <;> cases showFloatingAppBar <;>
    exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem fslp_listContent_equiv (currentCat : FslpCategory) (showSelected : Bool) :
    ∃ endSt,
      Jvm.runJvmRes fslpUiHooks 800
        FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_1_prog
        (initComposeState
          [(0, .ext (.user (.objId 1 0))),
           (1, .i32 (if showSelected then 1 else 0)),
           (2, .ext (.user (.cat currentCat))),
           (3, .ext (.lambda "setCat" 0 1)),
           (4, .ext (.user (.tagged 1 "innerPadding"))),
           (5, .ext .composer),
           (6, .i32 0)]
          (fslpLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [fslpExpectedListColumnStub currentCat showSelected] := by
  cases currentCat <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem fslp_settingsCategoryList_equiv
    (currentCat : FslpCategory) (showSelected showFloatingAppBar : Bool) :
    ∃ endSt,
      Jvm.runJvmRes fslpUiHooks 300
        FullscreenSettingsListPaneKt_SettingsCategoryList_prog
        (initComposeState
          [(0, .ext (.user (.cat currentCat))),
           (1, .i32 (if showSelected then 1 else 0)),
           (2, .ext (.user (.objId 1 0))),
           (3, .ext (.lambda "setCat" 0 1)),
           (4, .i32 (if showFloatingAppBar then 1 else 0)),
           (5, .ext (.lambda "onBack" 0 0)),
           (6, .ext (.modifier [])),
           (7, .ext .composer),
           (8, .i32 0),
           (9, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "Scaffold" [] [.fillMaxSize none]
           [.custom "ScaffoldTopBar" [] []
              [.custom "TopBarSlot" [("onBack", "onBack")]
                [.widthDp (if showFloatingAppBar then 1 else 0)] []],
            .custom "ScaffoldContent" [] []
              [.custom "ContentSlot" [("currentCategory", currentCat.title), ("setCat", "setCat")]
                [.widthDp (if showSelected then 1 else 0)] []]]] ∧
      endSt.heap.updateScopeLambda.isSome = true :=
  runComposeUi_ui_and_updateScope (sk := false) rfl rfl

theorem fslp_fullscreenSettingsListPane_equiv_and_skipping
    (currentCat : FslpCategory) (isListVisible isDetailVisible : Bool) :
    let bothVisible := isDetailVisible && isListVisible
    ∃ st1 st2,
      Jvm.runJvmRes fslpUiHooks 300
        FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog
        (fslpPaneInitState currentCat isListVisible isDetailVisible) = some (.unit, st1) ∧
      st1.heap.rootNodes =
        [.custom "SettingsCategoryList"
          [("currentCategory", currentCat.title),
           ("showSelected", if bothVisible then "true" else "false"),
           ("setCat", "setCat"),
           ("showFloatingAppBar", if bothVisible then "true" else "false"),
           ("onBack", "onBack")] [] []] ∧
      st1.heap.updateScopeLambda.isSome = true ∧
      Jvm.runJvmRes fslpUiHooks 300
        FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog
        (fslpPaneInitState currentCat isListVisible isDetailVisible
          (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  have heval : fslpRunTwoPass currentCat isListVisible isDetailVisible =
      some (.unit,
        [.custom "SettingsCategoryList"
          [("currentCategory", currentCat.title),
           ("showSelected", if isDetailVisible && isListVisible then "true" else "false"),
           ("setCat", "setCat"),
           ("showFloatingAppBar", if isDetailVisible && isListVisible then "true" else "false"),
           ("onBack", "onBack")] [] []],
        true, .unit, true, []) := by
    cases isDetailVisible
    · rfl
    · cases isListVisible <;> rfl
  unfold fslpRunTwoPass at heval
  cases h1 : Jvm.runJvmResFast fslpUiHooks 300
      FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog 0
      FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog
      (fslpPaneInitState currentCat isListVisible isDetailVisible) with
  | none => simp [h1] at heval
  | some p1 =>
    cases p1 with
    | mk r1 st1 =>
      simp only [h1] at heval
      cases h2 : Jvm.runJvmResFast fslpUiHooks 300
          FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog 0
          FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog
          (fslpPaneInitState currentCat isListVisible isDetailVisible
            (beginRecomposeHeap st1.heap) st1.jvmHeap) with
      | none => simp [h2] at heval
      | some p2 =>
        cases p2 with
        | mk r2 st2 =>
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, hn1, hupd, rfl, hsk, hn2⟩
          exact ⟨st1, st2,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1, hn1, hupd,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h2, hsk, hn2⟩

end UiSettings.KotlinJvmVerification
